"""Index completed local artifacts and snapshot current orchestration sources.

No builds, proof generation, cache deletion, or network operations. Completed
Windows artifacts are read-back hashed in place; current scripts are copied to
a new checkpoint. This is a local recovery copy, not an off-machine backup.
"""
from __future__ import annotations

import argparse
import datetime
from pathlib import Path
import json
import os
import sys
import uuid

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, inventory, json_new, outside_git, sha


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private-root", type=Path, required=True)
    parser.add_argument("--tools", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    root = outside_git(args.private_root).resolve(strict=True)
    label = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ") + "." + uuid.uuid4().hex[:8]
    output = root / "checkpoints" / ("recovery-index." + label)
    output.mkdir(parents=True, mode=0o700)
    scripts = inventory(args.tools, exclude=["__pycache__"])
    for entry in scripts:
        copy_verified(args.tools / entry["path"], output / "rebuild-tools" / entry["path"])

    roles = {
        "frozen_wrapper_sources": root / "wrapper-source",
        "native_fixture": root / "phase1/monad-l2-fixture",
        "native_windows_wrapper_build": root / "wrapper",
        "source_acceptance_build": root / "acceptance-builds",
        "initialized_monad_source": root / "checkpoints/monad-initialized-source-20261203",
    }
    for path in sorted((root / "checkpoints").glob("native-fixture.*")):
        if (path / "checkpoint.json").is_file():
            roles["native_preservation_provenance_" + path.name] = path
    for path in sorted((root / "checkpoints").glob("original-globalinfo*")):
        if (path / "receipt.json").is_file():
            roles["registered_globalinfo_recovery_" + path.name] = path
    git_snapshot = root / "checkpoints/monad-pinned-git-objects-20261203"
    if (git_snapshot / "restore-acceptance/receipt.json").is_file():
        roles["offline_pinned_git_objects_and_verified_restore"] = git_snapshot
    complete = {}
    for role, path in roles.items():
        if not path.is_dir():
            raise FileNotFoundError(f"completed artifact directory missing: {path}")
        complete[role] = {"path": path.relative_to(root).as_posix(), "read_back_files": inventory(path)}
    downloads = []
    # The original download receipts already attest the large archives. Index
    # those receipt bytes here without silently reclassifying active downloads.
    for directory in [root / "downloads", root / "dma/downloads"]:
        if directory.exists():
            for source in sorted(directory.glob("*.receipt.json")):
                downloads.append({"path": source.relative_to(root).as_posix(), "bytes": source.stat().st_size,
                                  "sha256": sha(source)})
    receipt = {
        "format": "local-zisk-wrapper-recovery-index-v1", "created_utc": label,
        "private_root": str(root), "completed": complete, "download_receipts": downloads,
        "orchestration_sources": {"path": "rebuild-tools", "files": scripts,
                                  "all_copies_read_back_verified": True},
        "remaining_dependencies_at_checkpoint": [
            "Finish and preserve the DMA-capable guest compiler installation and its exact source/patch/build receipts.",
            "Build the original Monad guest ELF; run it and require byte-for-byte equality with the preserved native output/statement.",
            "Finish the CPU-compatible pinned ZisK CLI and preserve binary, build receipts, libraries, and source overrides.",
            "Generate/validate the original Poseidon2 proving key from pinned fixed tables/circuits; require the registered setup key.",
            "Derive the program key from a fresh program-setup cache; require the registered program key.",
            "Generate the uncompressed VadcopFinal leaf and independently verify it with the explicit setup key.",
            "Build the pinned SDK proof_fixture extractor; verify program/statement binding and the three negative bindings.",
            "Export the matched FinalCompressed R1CS/dat/shared witness library; require the registered R1CS hash.",
            "Generate raw witness, then execute the preserved source-acceptance binary and phase1_acceptance.py finalizer.",
            "Preserve the complete accepted Phase1 bundle on Windows; root then controls WSL shutdown and the Windows memory guard.",
            "Run the frozen repaired small-wrapper-v2 prover and fresh-process canonical/compact verification; preserve all receipts.",
        ],
        "source_acceptance_build_status": "complete; execution awaits regenerated registered raw witness",
        "wrapper_build_status": "complete; full proof awaits accepted Phase1 bundle",
        "excluded_from_source_archive": [".git files and directories"],
        "excluded_from_native_fixture_copy": ["native-build objects after final binaries/configuration were copied and checked"],
        "delete_performed": False, "off_machine_backup": False,
        "active_jobs_and_future_script_edits_require_later_checkpoint": True,
    }
    json_new(output / "recovery-index.json", receipt)
    print(json.dumps({"checkpoint": str(output), "receipt_sha256": sha(output / "recovery-index.json"),
                      "script_files": len(scripts),
                      "completed_files_read_back": sum(len(v["read_back_files"]) for v in complete.values())}, indent=2))


if __name__ == "__main__":
    main()
