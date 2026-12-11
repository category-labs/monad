"""Immutable, read-back-verified files for the local repaired-wrapper run."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import ctypes

CHUNK = 4 * 1024 * 1024


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def outside_git(path: Path) -> Path:
    resolved = path.expanduser().resolve()
    if any((ancestor / ".git").exists() for ancestor in (resolved, *resolved.parents)):
        raise ValueError(f"private artifact path is inside a Git checkout: {resolved}")
    return resolved


def json_new(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())


def json_atomic(path: Path, value) -> None:
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("w", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def inventory(root: Path, exclude=()) -> list[dict]:
    excluded = set(exclude)
    result = []
    for directory, children, names in os.walk(root, followlinks=False):
        children[:] = sorted(name for name in children if name not in excluded)
        for name in children + names:
            if (Path(directory) / name).is_symlink():
                raise ValueError(f"symlink is not a preserved regular file: {Path(directory) / name}")
        for name in sorted(names):
            path = Path(directory) / name
            if path.name in excluded:
                continue
            if not path.is_file():
                raise ValueError(f"not a regular preserved file: {path}")
            result.append({"path": path.relative_to(root).as_posix(),
                           "bytes": path.stat().st_size, "sha256": sha(path)})
    return result


def check_inventory(root: Path, entries: list[dict]) -> None:
    for entry in entries:
        relative = Path(entry["path"])
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError("receipt contains an unsafe relative path")
        file = root / relative
        if file.is_symlink() or file.stat().st_size != entry["bytes"] or sha(file) != entry["sha256"]:
            raise ValueError(f"preserved file differs from receipt: {file}")


def copy_verified(source: Path, destination: Path) -> dict:
    """Copy a stable regular file; existing matching copies are safe to resume."""
    if source.is_symlink() or not source.is_file():
        raise ValueError(f"not a regular source file: {source}")
    before = source.stat()
    expected = sha(source)
    if destination.exists():
        if destination.is_symlink() or destination.stat().st_size != before.st_size or sha(destination) != expected:
            raise FileExistsError(f"refusing to replace a different preserved file: {destination}")
    else:
        destination.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        temporary = destination.with_name(destination.name + ".partial")
        with source.open("rb") as src, temporary.open("wb") as dst:
            shutil.copyfileobj(src, dst, CHUNK)
            dst.flush()
            os.fsync(dst.fileno())
        if sha(temporary) != expected:
            raise ValueError(f"copy failed read-back verification: {temporary}")
        os.replace(temporary, destination)
    after = source.stat()
    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns) or sha(source) != expected:
        raise ValueError(f"source changed during preservation: {source}")
    return {"bytes": before.st_size, "sha256": expected,
            "destination_read_back_verified": True}


def preserve_tree(source: Path, destination: Path) -> dict:
    source = source.resolve(strict=True)
    destination = outside_git(destination)
    if source == destination:
        return {"same_primary_directory": True, "files": inventory(source),
                "independent_copy": False, "off_machine_backup": False}
    if source in destination.parents or destination in source.parents:
        raise ValueError("preservation trees must not contain one another")
    before = inventory(source)
    for entry in before:
        copy_verified(source / entry["path"], destination / entry["path"])
    check_inventory(source, before)
    check_inventory(destination, before)
    return {"source": str(source), "destination": str(destination), "files": before,
            "all_files_read_back_verified": True, "independent_copy": True,
            "off_machine_backup": False}


def resource_observation(work: Path, preservation: Path) -> dict:
    memory = {}
    if os.name == "nt":
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong)] + [
                (name, ctypes.c_ulonglong) for name in ["total_phys", "avail_phys", "total_page_file",
                    "avail_page_file", "total_virtual", "avail_virtual", "avail_extended_virtual"]]
        status = MemoryStatus()
        status.length = ctypes.sizeof(status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        memory = {"MemTotal_bytes": status.total_phys, "MemAvailable_bytes": status.avail_phys,
                  "CommitLimit_bytes": status.total_page_file,
                  "AvailableCommit_bytes": status.avail_page_file,
                  "interpretation": "GlobalMemoryStatusEx ullAvailPageFile is available commit, not free disk or merely swap."}
    elif Path("/proc/meminfo").exists():
        for line in Path("/proc/meminfo").read_text().splitlines():
            key, value = line.split(":", 1)
            if key in {"MemTotal", "MemAvailable", "SwapTotal", "SwapFree", "CommitLimit", "Committed_AS"}:
                memory[key + "_bytes"] = int(value.split()[0]) * 1024
    return {"memory": memory,
            "work_filesystem_free_bytes": shutil.disk_usage(work).free,
            "preservation_filesystem_free_bytes": shutil.disk_usage(preservation).free,
            "caution": "On WSL, ext4 free space is not Windows physical free space; use a /mnt/c preservation root. No RAM, swap, pagefile, or WSL settings are changed."}
