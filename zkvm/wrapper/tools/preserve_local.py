"""Create and read back a private, checksummed snapshot outside the source trees.

Usage: python preserve_local.py OUTPUT.zip label=PATH [label=PATH ...]
Directory inputs exclude build/cache directories listed in EXCLUDE. Supply any
required generated artifacts explicitly, under separate labels. This preserves
selected files locally; it does not establish an off-machine backup.
"""

import hashlib
import json
import os
from pathlib import Path
import sys
import zipfile

EXCLUDE = {".git", "target", "build", "node_modules", "__pycache__", ".venv"}
CHUNK = 4 * 1024 * 1024


def digest(stream):
    value = hashlib.sha256()
    while chunk := stream.read(CHUNK):
        value.update(chunk)
    return value.hexdigest()


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    output = Path(sys.argv[1]).resolve()
    inputs = []
    names = set()
    for argument in sys.argv[2:]:
        label, raw_path = argument.split("=", 1)
        if not label or label in {".", ".."} or label in names or any(c in label for c in "/\\:"):
            raise ValueError("labels must be unique simple path components")
        names.add(label)
        path = Path(raw_path).resolve(strict=True)
        if path == output or path in output.parents:
            raise ValueError("snapshot output must be outside every input tree")
        inputs.append((label, path))
    output.parent.mkdir(parents=True, exist_ok=True)
    receipt = output.with_suffix(output.suffix + ".receipt.json")
    if receipt.exists():
        raise FileExistsError(receipt)
    manifest = {"inputs": {k: str(v) for k, v in inputs},
                "excluded_directory_names": sorted(EXCLUDE), "files": []}
    with zipfile.ZipFile(output, "x", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=1, allowZip64=True) as archive:
        for label, root in inputs:
            paths = []
            if root.is_file():
                paths = [(root, label + "/" + root.name)]
            else:
                for directory, dirs, files in os.walk(root, followlinks=False):
                    for name in dirs:
                        if name not in EXCLUDE and (Path(directory) / name).is_symlink():
                            raise ValueError(f"explicitly resolve symlink before snapshot: {Path(directory) / name}")
                    dirs[:] = sorted(d for d in dirs if d not in EXCLUDE)
                    for name in sorted(files):
                        path = Path(directory) / name
                        if path.is_symlink():
                            raise ValueError(f"explicitly resolve symlink before snapshot: {path}")
                        paths.append((path, label + "/" + path.relative_to(root).as_posix()))
            for path, member in paths:
                before = path.stat()
                value = hashlib.sha256()
                with path.open("rb") as source, archive.open(member, "w", force_zip64=True) as dest:
                    while chunk := source.read(CHUNK):
                        value.update(chunk)
                        dest.write(chunk)
                after = path.stat()
                if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
                    raise RuntimeError(f"file changed during snapshot: {path}")
                manifest["files"].append({"path": member, "bytes": after.st_size,
                                           "sha256": value.hexdigest()})
        archive.writestr("MANIFEST.json", json.dumps(manifest, indent=2) + "\n")
    with zipfile.ZipFile(output) as archive:
        for entry in manifest["files"]:
            with archive.open(entry["path"]) as stream:
                if digest(stream) != entry["sha256"]:
                    raise RuntimeError(f"snapshot checksum mismatch: {entry['path']}")
    with output.open("rb") as stream:
        archive_hash = digest(stream)
    result = {"archive": str(output), "sha256": archive_hash,
              "files": len(manifest["files"]), "bytes": output.stat().st_size,
              "all_members_read_back_and_verified": True,
              "off_machine_backup": False}
    receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
