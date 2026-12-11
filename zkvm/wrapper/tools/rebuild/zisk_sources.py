#!/usr/bin/env python3
"""Provision pinned public ZisK dependencies without executing downloaded code.

Downloads remain outside Git. Existing files are verified, never silently
replaced. Each completed transfer gets a SHA-256/size/URL receipt. This tool
does not install toolchains, extract archives, build, run setup, or prove.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import urllib.request

DEFAULT = Path("C:/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/downloads")
CATALOG = Path(__file__).with_suffix(".json")


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1024 * 1024):
            value.update(chunk)
    return value.hexdigest()


def fetch(spec, directory):
    destination = directory / spec["filename"]
    if not destination.is_file():
        partial = destination.with_name(destination.name + ".partial")
        request = urllib.request.Request(spec["url"], headers={"User-Agent": "monad-zisk-rebuild/1", "Accept": "application/octet-stream"})
        total = 0
        with urllib.request.urlopen(request, timeout=60) as response, partial.open("wb") as output:
            announced = response.headers.get("Content-Length")
            if announced and int(announced) > spec["max_bytes"]:
                raise ValueError(f"{spec['id']}: announced size exceeds cap")
            while chunk := response.read(1024 * 1024):
                total += len(chunk)
                if total > spec["max_bytes"]:
                    raise ValueError(f"{spec['id']}: received size exceeds cap")
                output.write(chunk)
        measured = digest(partial)
        if "sha256" in spec and measured != spec["sha256"]:
            raise ValueError(f"{spec['id']}: SHA-256 mismatch")
        if "bytes" in spec and total != spec["bytes"]:
            raise ValueError(f"{spec['id']}: length mismatch")
        partial.rename(destination)
    measured = digest(destination)
    size = destination.stat().st_size
    if "sha256" in spec and measured != spec["sha256"]:
        raise ValueError(f"{spec['id']}: existing SHA-256 mismatch")
    if "bytes" in spec and size != spec["bytes"]:
        raise ValueError(f"{spec['id']}: existing length mismatch")
    receipt = {"id": spec["id"], "url": spec["url"], "path": str(destination.resolve()),
               "bytes": size, "sha256": measured, "checked_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "expected_sha256": spec.get("sha256"), "expected_sha256_source": spec.get("sha256_source"),
               "executed": False}
    destination.with_name(destination.name + ".receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ids", nargs="*")
    parser.add_argument("--directory", type=Path, default=DEFAULT)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    catalog = json.loads(CATALOG.read_text(encoding="utf-8"))
    if args.list:
        print(json.dumps(catalog, indent=2))
        return
    selected = {entry["id"]: entry for entry in catalog["artifacts"]}
    if not args.ids or any(name not in selected for name in args.ids):
        parser.error("supply artifact IDs from --list")
    args.directory.mkdir(parents=True, exist_ok=True)
    for name in args.ids:
        fetch(selected[name], args.directory)


if __name__ == "__main__":
    main()
