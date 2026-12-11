"""Stage the bridge and selected Plonky2 sources in a fresh sibling layout."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import ntpath
import os
from pathlib import Path, PurePosixPath, PureWindowsPath
import re
import stat
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True
from rebuild.wrapper_receipts import CHUNK, inventory, json_new, outside_git, sha


BRIDGE = PurePosixPath("monad/zkvm/wrapper/plonky2_bridge")
PLONKY2 = PurePosixPath("plonky2")
BASE_INPUTS = {
    "hypercat/Cargo.toml",
    "hypercat/hypercat/Cargo.toml",
    "hypercat/build/backends/blst/bindings/rust/Cargo.toml",
    "monad/zkvm/wrapper/adapter/Cargo.toml",
    "monad/zkvm/wrapper/results/phase1/profile.json",
}
GENERATED_DIRS = {"target", "build", "out", "dist", "cmakefiles", "__pycache__"}
GENERATED_SUFFIXES = {
    ".a", ".dll", ".dylib", ".exe", ".lib", ".o", ".obj", ".pdb", ".profdata",
    ".profraw", ".pyc", ".rlib", ".rmeta", ".so",
}


def windows_reserved(part: str) -> bool:
    if hasattr(ntpath, "isreserved"):
        return ntpath.isreserved(part)
    return PureWindowsPath(part).is_reserved()


def relative_name(name: str) -> PurePosixPath:
    for part in name.split("/"):
        if (
            not part
            or part.casefold() in {".", "..", ".git"}
            or part.endswith((".", " "))
            or any(ord(char) < 32 or char in '<>:"\\|?*' for char in part)
            or windows_reserved(part)
        ):
            raise ValueError(f"unsafe staging path: {name!r}")
    return PurePosixPath(name)


def unlinked(path: Path) -> Path:
    absolute = Path(os.path.abspath(path.expanduser()))
    if absolute.resolve(strict=True) != absolute:
        raise ValueError(f"source or output parent resolves through a link: {absolute}")
    return absolute


def regular_source(path: Path) -> Path:
    path = unlinked(path)
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected a regular source file: {path}")
    return path


def source_path(path: PurePosixPath) -> bool:
    return (
        not any(
            part in GENERATED_DIRS or part.startswith(("target-", "build-"))
            for part in map(str.casefold, path.parts[:-1])
        )
        and path.suffix.casefold() not in GENERATED_SUFFIXES
        and path.name.casefold() not in {"cmakecache.txt", "install_manifest.txt"}
    )


def bridge_sources(monad: Path) -> dict[PurePosixPath, Path]:
    root = unlinked(monad / BRIDGE.relative_to("monad"))
    src = unlinked(root / "src")
    files = {
        BRIDGE / name: regular_source(root / name)
        for name in ("Cargo.toml", "Cargo.lock", "README.md")
    }
    for path in src.rglob("*"):
        unlinked(path)
        if not path.is_dir():
            relative = relative_name(path.relative_to(root).as_posix())
            if source_path(relative):
                files[BRIDGE / relative] = regular_source(path)
    for name in ("src/lib.rs", "src/main.rs"):
        if BRIDGE / name not in files:
            raise ValueError(f"bridge source is missing: {name}")
    return files


def plonky2_sources(root: Path) -> dict[PurePosixPath, Path]:
    listing = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
        cwd=root,
    )
    paths = set(listing.decode("utf-8").split("\0")) - {""}
    paths.add("Cargo.lock")
    files = {}
    for name in sorted(paths):
        relative = relative_name(name)
        if source_path(relative):
            files[PLONKY2 / relative] = regular_source(root / relative)
    for name in ("Cargo.toml", "plonky2/Cargo.toml"):
        if PLONKY2 / name not in files:
            raise ValueError(f"Plonky2 source is missing: {name}")
    return files


def base_members(archive: tarfile.TarFile) -> dict[PurePosixPath, tarfile.TarInfo]:
    selected = {}
    names = set()
    for member in archive:
        path = relative_name(member.name.rstrip("/") if member.isdir() else member.name)
        key = path.as_posix().casefold()
        if (
            key in names
            or path.parts[0] not in {"monad", "hypercat", "plonky2"}
            or not (member.isdir() or member.type in {tarfile.REGTYPE, tarfile.AREGTYPE})
        ):
            raise ValueError(f"unexpected archive member: {member.name!r}")
        names.add(key)
        bridge = BRIDGE.as_posix()
        if key != bridge and not key.startswith(bridge + "/") and not path.is_relative_to(PLONKY2):
            selected[path] = member
    for name in sorted(BASE_INPUTS):
        member = selected.get(PurePosixPath(name))
        if member is None or member.isdir():
            raise ValueError(f"base archive is missing {name}")
    return selected


def copy_file(stream, output: Path, path: PurePosixPath, mode: int) -> dict:
    target = output / path
    target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    digest = hashlib.sha256()
    size = 0
    with target.open("xb") as destination:
        while chunk := stream.read(CHUNK):
            destination.write(chunk)
            digest.update(chunk)
            size += len(chunk)
    target.chmod(0o700 if mode & stat.S_IXUSR else 0o600)
    return {"path": path.as_posix(), "bytes": size, "sha256": digest.hexdigest()}


def git_head(root: Path) -> str:
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()


def stage(base: Path, expected: str, monad: Path, plonky2: Path, output: Path) -> dict:
    if not re.fullmatch(r"[0-9A-Fa-f]{64}", expected):
        raise ValueError("expected a 64-digit SHA-256 checksum")
    expected = expected.lower()
    base = regular_source(base)
    monad, plonky2 = unlinked(monad), unlinked(plonky2)
    output = Path(os.path.abspath(output.expanduser()))
    unlinked(output.parent)
    if output.exists() or output.is_symlink():
        raise FileExistsError("use a fresh staging directory")
    output = outside_git(output)
    sources = bridge_sources(monad) | plonky2_sources(plonky2)
    heads = {"monad": git_head(monad), "plonky2": git_head(plonky2)}

    entries = []
    with base.open("rb") as raw:
        if hashlib.file_digest(raw, "sha256").hexdigest() != expected:
            raise ValueError("base archive SHA-256 mismatch")
        raw.seek(0)
        with tarfile.open(fileobj=raw, mode="r:*") as archive:
            members = base_members(archive)
            output.mkdir(mode=0o700)
            for path, member in members.items():
                if member.isdir():
                    (output / path).mkdir(parents=True, exist_ok=True, mode=0o700)
                    continue
                with archive.extractfile(member) as stream:
                    entry = copy_file(stream, output, path, member.mode)
                if entry["bytes"] != member.size:
                    raise ValueError(f"incomplete archive member: {path}")
                entries.append(entry)
        raw.seek(0)
        if hashlib.file_digest(raw, "sha256").hexdigest() != expected:
            raise ValueError("base archive changed during staging")

    for path, source in sorted(sources.items()):
        with source.open("rb") as stream:
            entry = copy_file(stream, output, path, source.stat().st_mode)
        if sha(source) != entry["sha256"]:
            raise ValueError(f"source changed during staging: {source}")
        entries.append(entry)

    entries.sort(key=lambda entry: entry["path"])
    if sorted(inventory(output), key=lambda entry: entry["path"]) != entries:
        raise ValueError("staged source inventory or checksum differs")
    manifest = output / "source-files.json"
    json_new(manifest, entries)
    if json.loads(manifest.read_text(encoding="utf-8")) != entries:
        raise ValueError("staged source manifest read-back differs")
    receipt = {
        "format": "zisk-inner-retune-staging-v1",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "output": str(output),
        "base_archive": {"path": str(base), "sha256": expected},
        "source_checkouts": {
            "monad": {"path": str(monad), "head": heads["monad"]},
            "plonky2": {"path": str(plonky2), "head": heads["plonky2"]},
        },
        "source_files": len(entries),
        "source_bytes": sum(entry["bytes"] for entry in entries),
        "source_manifest_sha256": sha(manifest),
        "all_staged_files_read_back_verified": True,
    }
    json_new(output / "staging-provenance.json", receipt)
    return receipt


def main() -> None:
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-archive", required=True, type=Path)
    parser.add_argument("--base-sha256", required=True)
    parser.add_argument("--monad", required=True, type=Path)
    parser.add_argument("--plonky2", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    try:
        receipt = stage(args.base_archive, args.base_sha256, args.monad, args.plonky2, args.out)
    except (OSError, ValueError, subprocess.CalledProcessError, tarfile.TarError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
