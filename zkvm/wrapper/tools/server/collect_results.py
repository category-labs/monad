"""Package completed server evidence for checksum-verified copy-back.

Acquires the same per-user scheduling lock as server_env.sh. This is a recovery
collection, not a claim that every stage succeeded. Generated setup payloads are
excluded by default and explicitly listed for regeneration; use --full-setup to
include them. Keep all producers stopped while this command runs.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

from transfer_bundle import pack, private_new, regular_files, require, sha, write_json


def select_files(root, full_setup=False):
    files, excluded = [], []

    def add(path, name):
        require(path.is_file() and not path.is_symlink(), f"not a regular result: {path}")
        files.append({"source": str(path.resolve()), "path": name,
                      "bytes": path.stat().st_size, "sha256": sha(path),
                      "executable": bool(path.stat().st_mode & 0o111)})

    add(root / "INITIALIZATION.json", "run/INITIALIZATION.json")
    artifacts = root / "artifacts"
    for name in sorted(regular_files(artifacts)):
        path = artifacts / name
        setup_payload = name.startswith("phase1/poseidon2-setup/") and not (
            path.suffix in (".json", ".jsonl", ".log", ".sha256", ".pilout"))
        fixed_output = name.startswith("fixed-generators/output/") and path.suffix == ".bin"
        if (setup_payload or fixed_output) and not full_setup:
            excluded.append({"path": "artifacts/" + name, "bytes": path.stat().st_size,
                             "reason": "Regenerate from pinned inputs and recorded commands; bytes not backed up here."})
        else:
            add(path, "run/artifacts/" + name)
    for name in ("proofman-setup", "monad-zisk-relation", "monad-zisk-plonky2-bridge"):
        binary = root / "work/cargo-target/release" / name
        if binary.is_file():
            add(binary, "run/binaries/" + name)
    return files, excluded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-root", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--full-setup", action="store_true")
    args = parser.parse_args()
    require(sys.platform.startswith("linux"), "collection runs on the Linux server")
    import fcntl
    os.umask(0o077)
    root = args.run_root.resolve(strict=True)
    output = args.output.resolve()
    require(not output.is_relative_to(root) and not root.is_relative_to(output),
            "collection output must not overlap the run tree")
    lock = Path.home() / ".cache/zisk-wrapper/server-stage.lock"
    lock.parent.mkdir(parents=True, exist_ok=True)
    with lock.open("a+b") as stream:
        fcntl.flock(stream.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        files, excluded = select_files(root, args.full_setup)
        out = private_new(output)
        scope = out / "COLLECTION.json"
        write_json(scope, {"format": "zisk-server-results-v1", "run_root": str(root),
            "full_setup": args.full_setup, "excluded_payloads": excluded,
            "proof_validity_inferred": False, "off_machine_backup": False,
            "local_completion": "Download, authenticate and unpack on the laptop before marking preserved.",
            "source_recovery": "Use the locally retained input package identified by INITIALIZATION.json.",
            "not_captured": ["compiler/object/dependency caches", "system package contents and toolchains",
                             "files outside artifacts/ except listed release binaries and initialization"]})
        files.append({"source": str(scope), "path": "COLLECTION.json", "bytes": scope.stat().st_size,
                      "sha256": sha(scope), "executable": False})
        plan = out / "transfer-plan.json"
        write_json(plan, {"format": "zisk-private-transfer-plan-v1",
                         "purpose": "Completed server evidence, including failures and regeneration exclusions",
                         "files": files})
        result = pack(plan, out / "bundle")
        print(json.dumps({**result, "excluded_files": len(excluded),
                          "excluded_bytes": sum(x["bytes"] for x in excluded)}, indent=2))


if __name__ == "__main__":
    main()
