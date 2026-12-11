"""Pack, authenticate, and restore explicitly selected private run artifacts.

No network access or command execution. A received archive and its manifest must
be authenticated by hashes obtained from the sending machine, not from the
untrusted archive itself. Only canonical regular-file archive members are used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import tarfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(name):
    require(isinstance(name, str) and name and not any(c in name for c in "\\:\0"),
            "invalid bundle name")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in name.split("/")),
            "noncanonical bundle path")
    return name


def private_new(path):
    path = Path(path).expanduser().resolve()
    require(not any((p / ".git").exists() for p in (path, *path.parents)),
            "private output must be outside Git")
    require(not path.exists(), "output exists; use a new directory")
    path.mkdir(parents=True, mode=0o700)
    return path


def write_json(path, value):
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def regular_files(root):
    result = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in dirs + names:
            path = Path(directory) / name
            require(not path.is_symlink(), f"symlink in bundle: {path}")
        for name in names:
            path = Path(directory) / name
            require(path.is_file(), f"nonregular file: {path}")
            result.add(path.relative_to(root).as_posix())
    return result


def verify(root, expected_manifest):
    root = Path(root).resolve(strict=True)
    manifest_file = root / "MANIFEST.json"
    require(sha(manifest_file) == expected_manifest.lower(), "manifest digest mismatch")
    manifest = json.loads(manifest_file.read_text(encoding="utf-8"))
    require(manifest.get("format") == "zisk-private-transfer-v1", "unknown manifest format")
    names = set()
    for entry in manifest["files"]:
        name = canonical(entry["path"])
        require(name != "MANIFEST.json" and name not in names, "duplicate or reserved path")
        names.add(name)
        path = root / name
        require(path.resolve(strict=True).is_relative_to(root), "path escapes bundle")
        require(path.is_file() and not path.is_symlink(), "not a regular file")
        require(path.stat().st_size == entry["bytes"] and sha(path) == entry["sha256"],
                f"payload differs: {name}")
        require(entry["mode"] in (0o600, 0o700), "unexpected payload mode")
    require(regular_files(root) == names | {"MANIFEST.json"}, "bundle inventory differs")
    return {"files": len(names), "bytes": sum(x["bytes"] for x in manifest["files"]),
            "manifest_sha256": expected_manifest.lower(), "verified": True}


def pack(plan_path, output):
    plan = json.loads(Path(plan_path).read_text(encoding="utf-8"))
    require(plan.get("format") == "zisk-private-transfer-plan-v1", "unknown plan format")
    names = set()
    prepared = []
    for entry in plan["files"]:
        name = canonical(entry["path"])
        require(name != "MANIFEST.json" and name not in names, "duplicate or reserved path")
        names.add(name)
        source = Path(entry["source"])
        require(source.is_absolute() and source.is_file() and not source.is_symlink(),
                f"source must be an absolute regular file: {source}")
        source = source.resolve(strict=True)
        require(source.stat().st_size == entry["bytes"] and sha(source) == entry["sha256"],
                f"source no longer matches plan: {source}")
        prepared.append((entry, source))
    out = private_new(output)
    root = out / "payload"
    root.mkdir(mode=0o700)
    entries = []
    for entry, source in prepared:
        target = root / entry["path"]
        target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        with source.open("rb") as src, target.open("xb") as dst:
            shutil.copyfileobj(src, dst, 4 * 1024 * 1024)
        require(target.stat().st_size == entry["bytes"]
                and sha(target) == entry["sha256"] and sha(source) == entry["sha256"],
                f"copy changed: {source}")
        mode = 0o700 if entry.get("executable", False) else 0o600
        target.chmod(mode)
        entries.append({"path": entry["path"], "bytes": entry["bytes"],
                        "sha256": entry["sha256"], "mode": mode})
    write_json(root / "MANIFEST.json", {"format": "zisk-private-transfer-v1",
               "purpose": plan.get("purpose"), "files": entries,
               "off_machine_backup": False,
               "scope": "Selected files only. Hashes authenticate bytes, not proof validity."})
    manifest_sha = sha(root / "MANIFEST.json")
    checked = verify(root, manifest_sha)
    archive_path = out / "transfer.tar"
    modes = {entry["path"]: entry["mode"] for entry in entries}
    with tarfile.open(archive_path, "w", format=tarfile.PAX_FORMAT) as archive:
        for name in sorted(names | {"MANIFEST.json"}):
            path = root / name
            member = archive.gettarinfo(str(path), arcname=name)
            member.uid = member.gid = 0
            member.uname = member.gname = ""
            member.mtime = 0
            member.mode = 0o600 if name == "MANIFEST.json" else modes[name]
            with path.open("rb") as stream:
                archive.addfile(member, stream)
    # Read every archive member back independently of the original file copy.
    by_name = {e["path"]: e for e in entries}
    by_name["MANIFEST.json"] = {"bytes": (root / "MANIFEST.json").stat().st_size,
                               "sha256": manifest_sha}
    with tarfile.open(archive_path) as archive:
        found = set()
        for member in archive:
            require(member.isfile() and member.name in by_name and member.name not in found,
                    "archive inventory differs")
            found.add(member.name)
            with archive.extractfile(member) as stream:
                actual = hashlib.file_digest(stream, "sha256").hexdigest()
            require(member.size == by_name[member.name]["bytes"]
                    and actual == by_name[member.name]["sha256"], "archive read-back mismatch")
        require(found == set(by_name), "archive member missing")
    receipt = {**checked, "archive_sha256": sha(archive_path),
               "archive_bytes": archive_path.stat().st_size,
               "source_plan_sha256": sha(plan_path), "off_machine_backup": False}
    write_json(out / "receipt.json", receipt)
    return receipt


def unpack(archive_path, expected_archive, expected_manifest, output):
    require(sha(archive_path) == expected_archive.lower(), "archive digest mismatch")
    with tarfile.open(archive_path) as archive:
        names = set()
        members = archive.getmembers()
        for member in members:
            name = canonical(member.name)
            require(member.isfile() and name not in names, "duplicate or nonregular member")
            require(member.mode in (0o600, 0o700), "unexpected archive mode")
            names.add(name)
        require("MANIFEST.json" in names, "manifest missing")
        out = private_new(output)
        for member in members:
            target = out / member.name
            target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            with archive.extractfile(member) as src, target.open("xb") as dst:
                shutil.copyfileobj(src, dst, 4 * 1024 * 1024)
            target.chmod(member.mode)
    return verify(out, expected_manifest)


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("pack")
    p.add_argument("--plan", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p = commands.add_parser("verify")
    p.add_argument("--directory", required=True, type=Path)
    p.add_argument("--manifest-sha256", required=True)
    p = commands.add_parser("unpack")
    p.add_argument("--archive", required=True, type=Path)
    p.add_argument("--archive-sha256", required=True)
    p.add_argument("--manifest-sha256", required=True)
    p.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.command == "pack":
        result = pack(args.plan, args.output)
    elif args.command == "verify":
        result = verify(args.directory, args.manifest_sha256)
    else:
        result = unpack(args.archive, args.archive_sha256, args.manifest_sha256, args.output)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
