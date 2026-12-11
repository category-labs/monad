"""Seal the measured size37-v1 run and its local recovery closure outside Git.

This copies existing evidence, checks pinned archive identities, and reads back
every output. It does not build, prove, fetch dependencies, or access a server.
Use a new output directory. Failed copies remain available for diagnosis.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil


BASELINE = "zisk-plonky2-size37-v1-20261208"
ARCHIVES = (
    ("input-package", "2af53d262dd4e274f419750550b3b2b1e4ad8e1e493f153fec18642ea719d432",
     "aec32959bc744902add98372a51f8dce066dc06fa63728b502f7267580404841"),
    ("checkpoint-006", "c9e966c5dfe9832d92e7aeec2e006be1ae89b2931da51a790059558d320b0b28",
     "fe19b385e3389e52c37ee62ff368633fa1f3a691f00be547b2d108b778343f3d"),
    ("recovery-evidence", "f8a1e8315431a5800097b1d1b7c46ab433e13c043de197ff1e1667243c71c33f",
     "cef7cdfd166f7e50e70cf5cf37d41de1144744c2ef97e8f7309de8c10f7dcf5a"),
)

# These small identities were checked against the sealed run and its archive
# manifests. Keep auxiliary mutable status separate from security evidence.
EVIDENCE_PINS = {
    "FINAL_RESULT.json": "bfbc301d4a624f411dd7ef3215b3f2ad105b6d1dae65404f259fc6540b8af0ea",
    "recovery/RESULT.json": "af587fbac95b73ea22efb35449d9f8694ee308369542c182780c5eeeb4838b10",
    "recovery/REVIEW.json": "4d591153d3d27d3c7886f7be105cc61b1a8ed7c40b34df5a8f11d9755f8495ee",
    "recovery/readback.json": "d6ce9f633f3530d2bdf6cec63157d1f582b713d35a5cf2b7d03c02fdbb71f426",
    "source/source-files.json": "d7ce67f23e8a10eec4e1ca7264026fed5e807a3808e1c7f82d4f6f32933d9c0e",
    "source/RESTORATION.json": "e7f9a7645afc83460de3dfca62ef81a68c8369fdbfd6f6a5e9272800c03188f2",
    "source/profile.json": "439f3931e799a7c54d9cd46108b352d9472520ae718fa5e2f20bf8ebc3da6755",
    "proof/report.json": "c907d5f0238add43fc407047349ac50ff9c02756b7e5ac2fcae798edc0785090",
    "proof/final.submission.bin": "5c568f798d4230677f614d5f4e64e5dac82f38abaf6e115ab4a612751fbee8f5",
    "proof/final.verifier.bin": "3ec9ff731a7d95681ffef50edee8a3062afb8759409135c0d85e6d8f5e037716",
    "scripts/transfer_bundle.py": "87964b292514b55f58e31b385f9f6ae6e3be05de1b6e7b1d2d24e8c75ea3e8f8",
}


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, value):
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def verify_evidence(extra):
    for relative, pin in EVIDENCE_PINS.items():
        if sha(extra[relative]) != pin:
            raise ValueError("Evidence differs from frozen registration: " + relative)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    run = args.run.resolve(strict=True)
    package = args.package.resolve(strict=True)
    output = args.output.resolve()
    if output.exists() or output.with_suffix(".seal.json").exists():
        raise FileExistsError("Choose a fresh baseline path")
    if any((parent / ".git").exists() for parent in (output, *output.parents)):
        raise ValueError("Private baseline must be outside Git")
    if any(output == root or output.is_relative_to(root) for root in (run, package)):
        raise ValueError("Output must be outside input trees")
    recovery = run / "clean-restore-replay-01"
    checkpoint = run / "checkpoint-006/restored"
    sources = recovery / "evidence-001/restored/run/portable-build-01/source-restoration"
    directories = (package, run / "checkpoint-006", recovery / "evidence-001")
    selected = []
    for directory, (label, archive_pin, manifest_pin) in zip(directories, ARCHIVES):
        selected.append((directory / "transfer.tar", label + "/transfer.tar", archive_pin))
        receipt = directory / "receipt.json"
        value = json.loads(receipt.read_text(encoding="utf-8-sig"))
        if value["archive_sha256"] != archive_pin or value["manifest_sha256"] != manifest_pin:
            raise ValueError("Unexpected existing receipt: " + str(receipt))
        selected.append((receipt, label + "/receipt.json", None))
    extra = {
        "FINAL_RESULT.json": run / "FINAL_RESULT.json",
        "RUN_STATUS_AT_FREEZE.json": run / "RUN_STATUS.json",
        "recovery/RESULT.json": recovery / "RESULT.json",
        "recovery/REVIEW.json": recovery / "final-review/REVIEW.json",
        "recovery/readback.json": recovery / "evidence-001/readback.json",
        "source/source-files.json": sources / "source-files.json",
        "source/RESTORATION.json": sources / "RESTORATION.json",
        "source/profile.json": sources / "sources/monad/zkvm/wrapper/results/phase1/profile.json",
        "proof/report.json": checkpoint / "run/artifacts/recursive-proof-001/report.json",
        "proof/final.submission.bin": checkpoint / "run/artifacts/recursive-public-001/final.submission.bin",
        "proof/final.verifier.bin": checkpoint / "run/artifacts/recursive-public-001/final.verifier.bin",
        "scripts/transfer_bundle.py": package / "payload/server/transfer_bundle.py",
        "scripts/freeze_recursion_baseline.py": Path(__file__).resolve(),
    }
    verify_evidence(extra)
    selected.extend((source, relative, EVIDENCE_PINS.get(relative))
                    for relative, source in extra.items())
    for source, _, _ in selected:
        if not source.is_file() or source.is_symlink():
            raise ValueError("Expected regular input file: " + str(source))
    required = sum(source.stat().st_size for source, _, _ in selected)
    output.parent.mkdir(parents=True, exist_ok=True)
    if shutil.disk_usage(output.parent).free < required + 1024**3:
        raise RuntimeError("Insufficient local space for an independent copy")
    os.umask(0o077)
    output.mkdir(mode=0o700)
    entries = []
    for source, relative, pin in selected:
        destination = output / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        before = source.stat()
        digest = hashlib.sha256()
        with source.open("rb") as inp, destination.open("xb") as out:
            while block := inp.read(4 * 1024 * 1024):
                digest.update(block)
                out.write(block)
            out.flush()
            os.fsync(out.fileno())
        after = source.stat()
        expected = digest.hexdigest()
        if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
            raise RuntimeError("Source changed during copy: " + str(source))
        if pin is not None and expected != pin:
            raise RuntimeError("Pinned identity mismatch: " + str(source))
        if destination.stat().st_size != before.st_size or sha(destination) != expected:
            raise RuntimeError("Read-back mismatch: " + relative)
        entries.append({"path": relative, "bytes": before.st_size, "sha256": expected})
        print(json.dumps({"copied_and_verified": relative, "bytes": before.st_size}), flush=True)

    result = json.loads((output / "FINAL_RESULT.json").read_text(encoding="utf-8-sig"))
    if result["complete_submission_bytes"] != 36759 or not result["genuine_zisk_input"]:
        raise ValueError("Unexpected proof result")
    if sha(output / "proof/final.submission.bin") != result["submission_sha256"]:
        raise ValueError("Proof/result mismatch")
    if sha(output / "proof/final.verifier.bin") != result["verifier_sha256"]:
        raise ValueError("Verifier/result mismatch")
    baseline = {
        "id": BASELINE, "frozen_utc": datetime.now(timezone.utc).isoformat(),
        "registration": result["registration_id"], "terminal_profile": "size37-v1",
        "standard_rounds": 3, "rows": result["actual_rows"],
        "complete_submission_bytes": 36759, "complete_bound_bytes": 37359,
        "registered_verifier_bytes": 1099,
        "source_inventory_sha256": sha(output / "source/source-files.json"),
        "source_snapshot_location": "recovery-evidence/transfer.tar: run/portable-build-01/source-restoration/sources/",
        "archive_pins": [{"directory": label, "archive_sha256": archive, "manifest_sha256": manifest}
                         for label, archive, manifest in ARCHIVES],
        "proof_generation_repeated_by_freeze": False,
        "clean_offline_verifier_build_and_replay_demonstrated": True,
        "clean_full_proving_regeneration_demonstrated": False,
        "security_certification": False, "off_machine_backup": False,
        "scope": "Independent local copies of the input package, final checkpoint, recovery evidence, and selected receipts. No reliance on server or WSL disks.",
        "excluded": "Generated full ZisK setup/fixed bulk data (87,612,368,488 bytes), build caches, and an entire OS image. Regenerate setup from pinned recipes; standard Linux build tools remain prerequisites.",
    }
    save(output / "baseline.json", baseline)
    readme = """# Frozen genuine ZisK size37-v1 baseline

This private recovery set freezes the measured 36,759-byte submission and its
1,099-byte registered verifier. Keep proof and witness data outside Git.

The input package, checkpoint-006, and recovery evidence are independent local
archive copies. Each archive is authenticated by baseline.json and the sibling
seal. Sources, dependencies, scripts, toolchain archives, private inputs, proof,
verifier, receipts, and runtime libraries are retained across these archives.
No path on the original server or a WSL virtual disk is required.

To restore, use scripts/transfer_bundle.py unpack with --archive,
--archive-sha256, --manifest-sha256, and a fresh --output directory. Use the
matching trusted pins from baseline.json. Restore each archive separately.
The recovery evidence contains the exact post-overlay source tree and the
successful offline ADX build/replay recipes, plus retained failed attempts.
Historical launchers record absolute paths; adapt their destinations in a new
working copy. Never modify or execute output-generating tools in this freeze.

Clean offline verifier rebuilding and unchanged-proof replay were demonstrated.
A clean repeat of full proving was not. The 87.6 GB of generated upstream setup
and fixed bulk payloads are excluded and must be regenerated from saved inputs.
The full original COLLECTION.json enumerates these exclusions. Linux OS/build
tools remain platform prerequisites; the precise tested replay runtime is saved.

This is an experimental quadratic-Goldilocks FRI profile, not a security
certification. The final packet meets the size target; ZK and recursive security
obligations are tracked in the repository audits. This directory is sealed by
hashes, not protected by write-once storage. A local copy is not an off-machine
backup. Subsequent parameter/source changes need a new baseline identifier.
"""
    with (output / "README.md").open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(readme)
    for name in ("baseline.json", "README.md"):
        path = output / name
        entries.append({"path": name, "bytes": path.stat().st_size, "sha256": sha(path)})
    save(output / "MANIFEST.json", {"format": "zisk-size37-freeze-v1", "files": entries})
    seal = {"id": BASELINE, "directory": str(output), "files": len(entries),
            "bytes": sum(entry["bytes"] for entry in entries),
            "manifest_sha256": sha(output / "MANIFEST.json"),
            "baseline_sha256": sha(output / "baseline.json"),
            "all_copied_payloads_readback_verified": True, "off_machine_backup": False}
    save(output.with_suffix(".seal.json"), seal)
    print(json.dumps(seal, indent=2), flush=True)


if __name__ == "__main__":
    main()
