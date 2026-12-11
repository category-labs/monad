"""Preserve a fresh source bundle for the synthetic Plonky2 recursion bridge.

Run only after source edits are quiescent. The archive retains the sibling
monad/hypercat/plonky2 layout required by Cargo path dependencies. It is a source
snapshot, not a proof receipt, a registered application profile, or a backup on
another machine. No build, proof, dependency installation, or remote access runs.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True

from wrapper_receipts import json_new, outside_git, sha
from wrapper_snapshot import git_files, source_files


REPOSITORIES = ("monad", "hypercat", "plonky2")
PLONKY2_REVISION = "5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f"
EXCLUDED_PARTS = {
    ".git", "target", "build", "cmakefiles", "__pycache__", ".venv",
    "node_modules", "artifacts", "artifact", "results", "output", "outputs",
    "size-probe-artifacts", "coverage", ".pytest_cache",
}
EXCLUDED_PREFIXES = (
    "target-", "build-", "artifacts-", "artifact-", "size-probe-artifacts-",
)
EXCLUDED_SUFFIXES = {
    ".exe", ".pdb", ".dll", ".obj", ".o", ".a", ".so", ".dylib",
    ".rlib", ".rmeta", ".profraw", ".profdata", ".pyc",
}
EXCLUDED_NAMES = {
    "final.proof.bin", "final.compact.bin", "final.verifier.bin",
    "cmakecache.txt", "install_manifest.txt",
}


def eligible_source(relative: Path) -> bool:
    """Filter generated directories/files without excluding source build.rs."""
    parts = [part.casefold() for part in relative.parts]
    return not (
        any(part in EXCLUDED_PARTS or part.startswith(EXCLUDED_PREFIXES)
            for part in parts[:-1])
        or relative.suffix.casefold() in EXCLUDED_SUFFIXES
        or parts[-1] in EXCLUDED_NAMES
    )


def recursion_sources(repos: Path) -> list[Path]:
    # This inventory includes native BLST files ignored by Git and the adapter,
    # tools, profile/ledger metadata, and comparison reports required by existing
    # local path dependencies. Do not relabel it as the old wrapper registration.
    selected = set(source_files(repos))
    monad = repos / "monad"
    bridge = monad / "zkvm/wrapper/plonky2_bridge"
    for path in git_files(monad):
        if path.is_relative_to(bridge) and path.is_file():
            if eligible_source(path.relative_to(bridge)):
                selected.add(path)
    # Include every bridge source even if a newly generated source is ignored by
    # Git; target/build trees are outside src and never walked here.
    for directory, children, names in os.walk(bridge / "src", followlinks=False):
        for name in children:
            if (Path(directory) / name).is_symlink():
                raise ValueError(f"linked bridge source directory: {Path(directory) / name}")
        children[:] = sorted(
            name for name in children
            if name.casefold() not in EXCLUDED_PARTS
            and not name.casefold().startswith(EXCLUDED_PREFIXES)
        )
        for name in names:
            path = Path(directory) / name
            if eligible_source(path.relative_to(bridge)):
                selected.add(path)
    plonky2 = repos / "plonky2"
    for path in git_files(plonky2):
        if path.is_file() and eligible_source(path.relative_to(plonky2)):
            selected.add(path)
    # Lockfiles may be ignored by a library workspace. Preserve the actual
    # resolved build input explicitly, and fail if a path dependency is absent.
    required = [
        bridge / "Cargo.toml", bridge / "Cargo.lock", bridge / "README.md",
        bridge / "src/lib.rs", bridge / "src/main.rs", bridge / "src/accounting.rs",
        bridge / "src/compiler.rs", bridge / "src/gadgets.rs",
        bridge / "src/input.rs", bridge / "src/recursion.rs",
        monad / "zkvm/wrapper/RECURSION_PLAN.md",
        monad / "zkvm/wrapper/BASELINE_FREEZE.md",
        monad / "zkvm/wrapper/tools/rebuild/recursion_snapshot.py",
        monad / "zkvm/wrapper/tools/rebuild/wrapper_snapshot.py",
        monad / "zkvm/wrapper/tools/rebuild/wrapper_receipts.py",
        plonky2 / "Cargo.toml", plonky2 / "Cargo.lock", plonky2 / "README.md",
        *[plonky2 / member / "Cargo.toml"
          for member in ("field", "maybe_rayon", "plonky2", "starky", "util")],
    ]
    for path in required:
        if not path.is_file():
            raise FileNotFoundError(f"required recursion source is missing: {path}")
        selected.add(path)
    files = sorted(selected, key=lambda path: path.relative_to(repos).as_posix())
    for path in files:
        relative = path.relative_to(repos)
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"unsafe source archive path: {path}")
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"snapshot supports regular source files only: {path}")
        # Reject symlinked parent directories too: resolving one would silently
        # import material from outside the intended sibling checkout layout.
        if path.resolve(strict=True) != path:
            raise ValueError(f"source path resolves through a link: {path}")
    return files


def repository_state(repos: Path) -> dict:
    result = {}
    for name in REPOSITORIES:
        root = repos / name
        head = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True
        ).strip()
        branch_result = subprocess.run(
            ["git", "symbolic-ref", "--quiet", "--short", "HEAD"],
            cwd=root, text=True, capture_output=True, check=False
        )
        if branch_result.returncode not in (0, 1):
            raise RuntimeError(f"cannot read {name} branch: {branch_result.stderr.strip()}")
        branch = branch_result.stdout.strip() if branch_result.returncode == 0 else None
        result[name] = {"head": head, "branch": branch}
    if result["plonky2"]["head"] != PLONKY2_REVISION:
        raise ValueError("Plonky2 HEAD differs from the pinned recursion backend")
    return result


def verify_sources(repos: Path, files: list[Path], entries: list[dict]) -> None:
    if recursion_sources(repos) != files:
        raise RuntimeError("source file inventory changed during capture")
    for path, entry in zip(files, entries):
        if path.stat().st_size != entry["bytes"] or sha(path) != entry["sha256"]:
            raise RuntimeError(f"source changed during capture: {path}")


def capture(repos: Path, output: Path) -> dict:
    if output.exists() or output.is_symlink():
        raise FileExistsError("use a fresh private directory; source snapshots are immutable")
    repos = repos.expanduser().resolve(strict=True)
    output = outside_git(output)
    if output.exists():
        raise FileExistsError("resolved output directory already exists")
    state = repository_state(repos)
    files = recursion_sources(repos)
    entries = [
        {"path": path.relative_to(repos).as_posix(), "bytes": path.stat().st_size,
         "sha256": sha(path)}
        for path in files
    ]
    output.mkdir(parents=True, mode=0o700, exist_ok=False)
    temporary = output / "sources.tar.gz.partial"
    with temporary.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw,
                           compresslevel=1, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w") as archive:
                for path, entry in zip(files, entries):
                    info = archive.gettarinfo(path, arcname=entry["path"])
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    info.mode = 0o700 if path.suffix in {".sh", ".py", ".pl"} else 0o600
                    with path.open("rb") as stream:
                        archive.addfile(info, stream)
        raw.flush()
        os.fsync(raw.fileno())
    # Verify every member's type, size and content, not just the tarball hash.
    with tarfile.open(temporary, "r:gz") as archive:
        members = archive.getmembers()
        if [member.name for member in members] != [entry["path"] for entry in entries]:
            raise ValueError("archive inventory differs from the source inventory")
        for member, entry in zip(members, entries):
            if not member.isfile() or member.size != entry["bytes"]:
                raise ValueError(f"archive member shape mismatch: {member.name}")
            stream = archive.extractfile(member)
            if stream is None:
                raise ValueError(f"archive member cannot be read: {member.name}")
            with stream:
                if hashlib.file_digest(stream, "sha256").hexdigest() != entry["sha256"]:
                    raise ValueError(f"archive read-back checksum mismatch: {member.name}")
    verify_sources(repos, files, entries)
    if repository_state(repos) != state:
        raise RuntimeError("repository HEAD or branch changed during source capture")
    archive_path = output / "sources.tar.gz"
    temporary.rename(archive_path)
    json_new(output / "source-files.json", entries)
    with (output / "source-files.sha256").open("x", encoding="utf-8", newline="\n") as stream:
        stream.writelines(entry["sha256"] + "  " + entry["path"] + "\n" for entry in entries)
        stream.flush()
        os.fsync(stream.fileno())
    receipt = {
        "format": "synthetic-recursion-source-bundle-v1",
        "captured_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Plonky2 bridge and synthetic recursion harness build sources",
        "registered_application_profile": None,
        "security_certification": False,
        "proof_generated_by_snapshot": False,
        "source_files": len(entries),
        "source_bytes": sum(entry["bytes"] for entry in entries),
        "archive_sha256": sha(archive_path),
        "archive_bytes": archive_path.stat().st_size,
        "source_manifest_sha256": sha(output / "source-files.json"),
        "repository_heads": {name: value["head"] for name, value in state.items()},
        "repository_branches": {name: value["branch"] for name, value in state.items()},
        "expected_plonky2_revision": PLONKY2_REVISION,
        "layout": "sibling monad/, hypercat/, plonky2/ paths retained",
        "includes_dirty_and_untracked_sources": True,
        "includes_bridge_sources_and_lockfile": True,
        "includes_native_blst_path_dependency": True,
        "includes_hypercat_and_plonky2_workspace_sources": True,
        "includes_adapter_tools_profiles_and_comparison_ledgers": True,
        "all_archive_members_read_back_verified": True,
        "source_inventory_and_content_rechecked": True,
        "registry_dependencies_vendored": False,
        "private_witness_capture_requested": False,
        "build_artifacts_included": False,
        "off_machine_backup": False,
        "permissions": "Unix requests private modes; Windows inherits the output parent's ACL.",
    }
    json_new(output / "source-audit.json", receipt)
    return receipt


def main() -> None:
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repos-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repos = args.repos_root.expanduser().resolve(strict=True)
    print(json.dumps(capture(repos, args.output), indent=2))


if __name__ == "__main__":
    main()
