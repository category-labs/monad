"""Archive the clean pinned Monad checkout and initialized submodule sources.

Only .git entries are excluded. No source or build directory is deleted. Run
before guest builds introduce target directories; unexpected untracked files
cause the cleanliness check to fail. Output belongs outside Git.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True
from wrapper_receipts import outside_git, sha, json_new

PIN = "3e01251d5df91144c1a8cd282bc3a53a44ed394a"


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def collect(root):
    paths = []
    for directory, children, names in os.walk(root, followlinks=False):
        children[:] = sorted(name for name in children if name != ".git")
        for name in children:
            path = Path(directory) / name
            if path.is_symlink():
                paths.append(path)
        for name in sorted(names):
            if name != ".git":
                paths.append(Path(directory) / name)
    return sorted(paths, key=lambda path: path.relative_to(root).as_posix())


def describe(root, path):
    result = {"path": path.relative_to(root).as_posix(), "mode": path.lstat().st_mode & 0o777}
    if path.is_symlink():
        target = os.readlink(path)
        if os.path.isabs(target) or not (path.parent / target).resolve().is_relative_to(root):
            raise ValueError(f"source symlink leaves the archived tree: {path}")
        result.update({"kind": "symlink", "target": target})
    elif path.is_file():
        result.update({"kind": "file", "bytes": path.stat().st_size, "sha256": sha(path)})
    else:
        raise ValueError(f"unsupported source entry: {path}")
    return result


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = args.source.resolve(strict=True)
    output = outside_git(args.output)
    if output.exists():
        raise FileExistsError("source checkpoints are immutable; choose a new directory")
    if git(source, "rev-parse", "HEAD").decode().strip() != PIN:
        raise ValueError("source does not have the accepted Monad revision")
    status = git(source, "status", "--porcelain=v1", "--untracked-files=normal")
    if status.strip():
        raise ValueError("source is not clean")
    submodules = git(source, "submodule", "status", "--recursive")
    paths = collect(source)
    entries = [describe(source, path) for path in paths]
    output.mkdir(parents=True, mode=0o700)
    with (output / "source-manifest.json").open("x", encoding="utf-8") as stream:
        json.dump(entries, stream, indent=2)
        stream.write("\n")
    with (output / "submodules.txt").open("xb") as stream:
        stream.write(submodules)
    archive_path = output / "monad-initialized-source.tar.gz"
    with archive_path.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=1, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w") as archive:
                for path, entry in zip(paths, entries):
                    info = archive.gettarinfo(path, arcname="monad/" + entry["path"])
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    if entry["kind"] == "file":
                        with path.open("rb") as stream:
                            archive.addfile(info, stream)
                    else:
                        archive.addfile(info)
    if paths != collect(source) or entries != [describe(source, path) for path in paths]:
        raise ValueError("source changed during capture")
    with tarfile.open(archive_path, "r:gz") as archive:
        if archive.getnames() != ["monad/" + entry["path"] for entry in entries]:
            raise ValueError("archive inventory differs")
        for entry in entries:
            member = archive.getmember("monad/" + entry["path"])
            if entry["kind"] == "symlink":
                if not member.issym() or member.linkname != entry["target"]:
                    raise ValueError("archive symlink differs")
            else:
                with archive.extractfile(member) as stream:
                    if hashlib.file_digest(stream, "sha256").hexdigest() != entry["sha256"]:
                        raise ValueError("archive member read-back mismatch")
    if git(source, "status", "--porcelain=v1", "--untracked-files=normal") != status:
        raise ValueError("Git source status changed while archiving")
    receipt = {"format": "monad-initialized-source-checkpoint-v1", "monad_revision": PIN,
               "files_and_links": len(entries), "source_bytes": sum(entry.get("bytes", 0) for entry in entries),
               "archive_bytes": archive_path.stat().st_size, "archive_sha256": sha(archive_path),
               "source_manifest_sha256": sha(output / "source-manifest.json"),
               "submodule_manifest_sha256": sha(output / "submodules.txt"),
               "exclusions": [".git files and directories"],
               "initialized_submodule_sources_included": True,
               "uninitialized_submodules": [line[1:].split()[1] for line in submodules.decode().splitlines() if line.startswith("-")],
               "all_archive_members_read_back_verified": True,
               "source_unchanged_during_capture": True, "off_machine_backup": False}
    json_new(output / "receipt.json", receipt)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
