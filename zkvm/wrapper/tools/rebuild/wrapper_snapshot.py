"""Capture fresh complete build sources for the repaired uniform-30 wrapper.

Run on Windows or Linux after source edits are frozen. The output is a new
private directory outside Git, not an update to the historical full-run package.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import sys

sys.dont_write_bytecode = True

from wrapper_receipts import outside_git, sha, json_new

PROFILE = "monad-zisk-small-wrapper-indexed-v2-uniform30"
SKIP = {".git", "target", "__pycache__", "CMakeFiles", ".venv", "node_modules"}
NATIVE_SUFFIXES = {".rs", ".c", ".cc", ".cpp", ".h", ".hpp", ".hxx", ".s", ".asm",
                   ".pl", ".py", ".sh", ".cmake", ".in", ".toml", ".md", ".txt",
                   ".inc", ".def", ".cu", ".cuh", ".json", ".yaml", ".yml", ".cfg",
                   ".lock", ".bat", ".ps1"}


def git_files(root: Path):
    encoded = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=root)
    return [root / name.decode("utf-8") for name in encoded.split(b"\0") if name]


def source_files(repos: Path) -> list[Path]:
    hypercat = repos / "hypercat"
    wrapper = repos / "monad/zkvm/wrapper"
    selected = set()
    members = {"hypercat", "hypercat-bench", "shielded", "shielded-demo", ".cargo"}
    top = {"Cargo.toml", "Cargo.lock", "LICENSE", "rust-toolchain", "rust-toolchain.toml"}
    for file in git_files(hypercat):
        relative = file.relative_to(hypercat)
        if file.is_file() and (relative.parts[0] in members or relative.as_posix() in top):
            selected.add(file)
    vendor = hypercat / "build/backends/blst"
    if not (vendor / "bindings/rust/Cargo.toml").is_file():
        raise FileNotFoundError("native BLST path dependency is missing")
    for directory, children, names in os.walk(vendor, followlinks=False):
        children[:] = sorted(name for name in children if name not in SKIP)
        for name in names:
            file = Path(directory) / name
            if (file.suffix.lower() in NATIVE_SUFFIXES or name.startswith("LICENSE") or name == "Makefile") and name not in {"CMakeCache.txt", "install_manifest.txt"}:
                selected.add(file)
    for file in git_files(repos / "monad"):
        if not file.is_relative_to(wrapper) or not file.is_file():
            continue
        relative = file.relative_to(wrapper)
        if (relative.parts[0] in {"adapter", "tools"}
                or relative.parts[:2] in {("results", "phase1"), ("results", "small-wrapper-masks")}
                or (len(relative.parts) == 1 and file.suffix == ".md")):
            if not any(part in SKIP for part in relative.parts):
                selected.add(file)
    # Include the exact historical checkers used to reconcile current outputs.
    for name in ["check_inputs.py", "check_run.py", "README.md"]:
        selected.add(wrapper / "results/small-wrapper-full" / name)
    required = [hypercat / "Cargo.lock", wrapper / "adapter/Cargo.lock",
                wrapper / "adapter/src/prover_parameters_v2.rs",
                wrapper / "tools/rebuild/run_wrapper.py"]
    for file in required:
        if file not in selected:
            raise ValueError(f"required source missing from snapshot inventory: {file}")
    result = sorted(selected, key=lambda p: p.relative_to(repos).as_posix())
    for file in result:
        if file.is_symlink() or not file.is_file():
            raise ValueError(f"snapshot supports regular files only: {file}")
    return result


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repos-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repos = args.repos_root.resolve(strict=True)
    output = outside_git(args.output)
    if output.exists():
        raise FileExistsError("use a new source-bundle directory; snapshots are immutable")
    files = source_files(repos)
    entries = [{"path": path.relative_to(repos).as_posix(), "bytes": path.stat().st_size,
                "sha256": sha(path)} for path in files]
    output.mkdir(parents=True, mode=0o700)
    temporary = output / "sources.tar.gz.partial"
    with temporary.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=1, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w") as archive:
                for path, entry in zip(files, entries):
                    info = archive.gettarinfo(path, arcname=entry["path"])
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    info.mode = 0o700 if path.suffix in {".sh", ".py", ".pl"} else 0o600
                    with path.open("rb") as stream:
                        archive.addfile(info, stream)
    for path, entry in zip(files, entries):
        if path.stat().st_size != entry["bytes"] or sha(path) != entry["sha256"]:
            raise RuntimeError(f"source changed while capturing: {path}")
    # Read every archive member back, rather than checking only the container hash.
    with tarfile.open(temporary, "r:gz") as archive:
        if archive.getnames() != [entry["path"] for entry in entries]:
            raise ValueError("archive member inventory differs from source inventory")
        for entry in entries:
            with archive.extractfile(entry["path"]) as stream:
                if hashlib.file_digest(stream, "sha256").hexdigest() != entry["sha256"]:
                    raise ValueError("archive read-back checksum mismatch")
    archive_path = output / "sources.tar.gz"
    temporary.rename(archive_path)
    json_new(output / "source-files.json", entries)
    with (output / "source-files.sha256").open("x", encoding="utf-8", newline="\n") as stream:
        stream.writelines(entry["sha256"] + "  " + entry["path"] + "\n" for entry in entries)
    heads = {name: subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repos / name, text=True).strip()
             for name in ["monad", "hypercat"]}
    receipt = {"format": "repaired-wrapper-source-bundle-v1", "profile": PROFILE,
               "feature": "small-wrapper-v2", "certification": False,
               "source_files": len(entries), "source_bytes": sum(e["bytes"] for e in entries),
               "archive_sha256": sha(archive_path), "archive_bytes": archive_path.stat().st_size,
               "source_manifest_sha256": sha(output / "source-files.json"),
               "repository_heads": heads, "includes_dirty_and_untracked_sources": True,
               "includes_native_blst_path_dependency": True,
               "includes_all_hypercat_workspace_members_and_lockfiles": True,
               "all_archive_members_read_back_verified": True,
               "private_witness_included": False, "off_machine_backup": False}
    json_new(output / "source-audit.json", receipt)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
