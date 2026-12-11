"""Restore authenticated source bundles into a fresh private server workspace.

Does not install dependencies, run setup, or start a proof. Historical absolute
paths in receipts remain provenance; new commands use the newly chosen root.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import tarfile

from transfer_bundle import canonical, private_new, require, sha, verify, write_json


def restore_sources(bundle, output):
    audit = json.loads((bundle / "source-audit.json").read_text(encoding="utf-8"))
    archive_path = bundle / "sources.tar.gz"
    files_path = bundle / "source-files.json"
    require(sha(archive_path) == audit["archive_sha256"], "source archive changed")
    require(sha(files_path) == audit["source_manifest_sha256"], "source manifest changed")
    entries = json.loads(files_path.read_text(encoding="utf-8"))
    expected = {}
    for entry in entries:
        name = canonical(entry["path"])
        require(name not in expected, "duplicate source entry")
        expected[name] = entry
    require(not output.exists(), "source destination exists")
    with tarfile.open(archive_path) as archive:
        members = archive.getmembers()
        require(len(members) == len(expected), "source inventory count differs")
        seen = set()
        for member in members:
            name = canonical(member.name)
            require(member.isfile() and name in expected and name not in seen,
                    "source archive has an unexpected member")
            require(member.size == expected[name]["bytes"], "source member size differs")
            seen.add(name)
        output.mkdir(parents=True, mode=0o700)
        for member in members:
            path = output / member.name
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            with archive.extractfile(member) as source, path.open("xb") as dest:
                shutil.copyfileobj(source, dest, 4 * 1024 * 1024)
            require(sha(path) == expected[member.name]["sha256"], "source read-back mismatch")
            path.chmod(0o700 if member.mode & 0o111 else 0o600)
    return {"archive_sha256": audit["archive_sha256"], "files": len(expected)}


def initialize(package, manifest_sha, run_root):
    package = package.resolve(strict=True)
    proposed = run_root.expanduser().resolve()
    require(not proposed.is_relative_to(package) and not package.is_relative_to(proposed),
            "run root must not overlap the authenticated package")
    checked = verify(package, manifest_sha)
    root = private_new(proposed)
    registered = restore_sources(package / "registered-recursion/source-bundle", root / "sources")
    support = restore_sources(package / "registration-support/source-bundle", root / "registration-support")
    (root / "work").mkdir(mode=0o700)
    fixture = root / "artifacts/phase1/monad-l2-fixture"
    fixture.mkdir(parents=True, mode=0o700)
    for original in sorted((package / "fixture").rglob("*")):
        if original.is_file():
            target = fixture / original.relative_to(package / "fixture")
            target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            with original.open("rb") as source, target.open("xb") as dest:
                shutil.copyfileobj(source, dest, 4 * 1024 * 1024)
            require(sha(original) == sha(target), "fixture copy mismatch")
    receipt = {"format": "zisk-server-initialization-v1", "package": str(package),
               "package_manifest_sha256": manifest_sha, "package_verified": checked,
               "run_root": str(root), "registered_recursion": registered,
               "registration_support": support, "proof_started": False,
               "dependency_installation_started": False, "off_machine_backup": False}
    write_json(root / "INITIALIZATION.json", receipt)
    return receipt


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--run-root", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(initialize(args.package, args.manifest_sha256, args.run_root), indent=2))


if __name__ == "__main__":
    main()
