"""Run one synthetic recursion chain and verify its complete submission publicly.

Schedule runs serially. This script builds nothing and changes no source or setup.
It records caller-supplied source/build provenance, then invokes one preserved
bridge executable. Public replay needs only final.submission.bin and its trusted
verifier data. FAILED.json overrides every intermediate receipt and final seal.
These are experimental synthetic proofs, not ZisK application proofs.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ACTIVE_RUN_ROOT = None
HEADER_BYTES = 60
STATEMENT_BYTES = 209
PUBLIC_BYTES = 68 * 8
BODY_OFFSET = HEADER_BYTES + STATEMENT_BYTES
MAGIC = b"MZKP2001"
PUBLIC_FILES = {"final.submission.bin", "final.verifier.bin"}
STAT_KEYS = ("submission_bytes", "submission_sha256", "complete_bound_bytes",
             "header_bytes", "statement_bytes", "omitted_public_bytes",
             "stock_compact_bytes")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    need(path.is_file() and not path.is_symlink(), f"not a regular metadata file: {path}")
    need(path.stat().st_size <= 16 * 1024 * 1024, f"metadata too large: {path}")
    return json.loads(path.read_text(encoding="utf-8-sig"))


def record(path):
    need(path.is_file() and not path.is_symlink(), f"not a regular file: {path}")
    before = path.stat()
    digest = sha(path)
    after = path.stat()
    need((before.st_size, before.st_mtime_ns) == (after.st_size, after.st_mtime_ns),
         f"file changed while reading: {path}")
    return {"bytes": after.st_size, "sha256": digest}


def write_bytes(path, data):
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def write_json(path, value):
    """Publish a fully written and read-back JSON file in this new run directory."""
    need(not path.exists(), f"refusing to replace {path}")
    payload = (json.dumps(value, indent=2) + "\n").encode("utf-8")
    temporary = path.with_name(path.name + ".tmp")
    write_bytes(temporary, payload)
    need(temporary.stat().st_size == len(payload)
         and sha(temporary) == hashlib.sha256(payload).hexdigest(),
         f"JSON readback mismatch: {path}")
    need(not path.exists(), f"unexpected existing output: {path}")
    os.replace(temporary, path)


def copy_checked(source, destination):
    expected = record(source)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, destination.open("xb") as dst:
        shutil.copyfileobj(src, dst)
        dst.flush()
        os.fsync(dst.fileno())
    need(record(source) == record(destination) == expected,
         f"copy/readback mismatch: {destination}")
    return expected


def relative_path(root, name):
    rel = PurePosixPath(name)
    need(name == rel.as_posix() and not rel.is_absolute()
         and all(part not in ("", ".", "..") for part in rel.parts)
         and "\\" not in name and ":" not in name,
         f"invalid receipt path: {name}")
    path = root / name
    need(path.resolve().is_relative_to(root.resolve()), f"receipt path escapes root: {name}")
    return path


def preserve_provenance(root, executable, source_manifest, build_receipt):
    provenance = root / "provenance"
    provenance.mkdir()
    binary = record(executable)
    source_record = copy_checked(source_manifest, provenance / "source-manifest.json")
    build = read_json(build_receipt)
    need(build["exit_status"] == 0, "build receipt does not report success")
    need(not (build_receipt.parent / "FAILED.json").exists(), "build has a FAILED marker")
    build_record = copy_checked(build_receipt, provenance / "build-result.json")
    for name, expected in build["files"].items():
        source = relative_path(build_receipt.parent, name)
        need(record(source) == expected, f"build receipt payload mismatch: {name}")
        copy_checked(source, relative_path(provenance / "build", name))
    runner = Path(__file__).resolve()
    runner_record = copy_checked(runner, provenance / "run_plonky2_submission.py")
    value = {"executable": {"path": str(executable), **binary},
             "source_manifest": {"path": str(source_manifest), **source_record},
             "build_receipt": {"path": str(build_receipt), **build_record},
             "runner": {"path": str(runner), **runner_record},
             "source_to_build_binding": "Caller-supplied source manifest and successful build receipt; no rebuild or independent compiler attestation is performed.",
             "off_machine_backup": False}
    write_json(provenance / "provenance.json", value)
    return value


def check_submission(stats, path, stock_compact_bytes, profile):
    actual = record(path)
    need(stats["verified"] is True and stats["statement_kind"] == "synthetic",
         "submission has not verified under the synthetic statement mapping")
    need(stats["submission_bytes"] == actual["bytes"]
         and stats["submission_sha256"] == actual["sha256"], "submission artifact mismatch")
    need(stats["header_bytes"] == HEADER_BYTES
         and stats["statement_bytes"] == STATEMENT_BYTES
         and stats["omitted_public_bytes"] == PUBLIC_BYTES, "submission framing changed")
    need(stats["stock_compact_bytes"] == stock_compact_bytes
         and actual["bytes"] == stock_compact_bytes - PUBLIC_BYTES + BODY_OFFSET,
         "submission and stock codec lengths disagree")
    need(actual["bytes"] <= stats["complete_bound_bytes"], "submission exceeds derived bound")
    if profile == "size37-v1":
        need(actual["bytes"] <= 40_000, "size37 submission exceeds 40000 bytes")
        need(stats["complete_bound_bytes"] <= 40_000,
             "size37 deterministic submission bound exceeds 40000 bytes")
    return actual


def check_header(data):
    need(len(data) > BODY_OFFSET and data[:8] == MAGIC, "unexpected submission header")
    need(int.from_bytes(data[40:48], "little") == len(data) - BODY_OFFSET,
         "unexpected body length")
    need(int.from_bytes(data[48:52], "little") == STATEMENT_BYTES,
         "unexpected statement length")
    need(data[52:60] == bytes(8), "reserved header bytes are nonzero")


def main():
    global ACTIVE_RUN_ROOT
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bridge-exe", type=Path, required=True)
    parser.add_argument("--source-manifest", type=Path, required=True)
    parser.add_argument("--build-receipt", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--repetitions", type=int, required=True)
    parser.add_argument("--statement-seed", type=int, default=0)
    parser.add_argument("--terminal-profile", choices=("size37-v1", "rate9-v1"), default="size37-v1")
    args = parser.parse_args()
    executable = args.bridge_exe.resolve(strict=True)
    source_manifest = args.source_manifest.resolve(strict=True)
    build_receipt = args.build_receipt.resolve(strict=True)
    need(args.out.is_absolute(), "output must be an absolute private path")
    root = args.out.resolve()
    need(not any((parent / ".git").exists() for parent in [root, *root.parents]),
         "private run output must be outside Git")
    need(1 <= args.repetitions <= 64 and 0 <= args.statement_seed < 2**64,
         "invalid synthetic parameters")
    root.mkdir(parents=True, exist_ok=False, mode=0o700)
    ACTIVE_RUN_ROOT = root
    provenance = preserve_provenance(root, executable, source_manifest, build_receipt)
    write_json(root / "invocation.json", {
        "argv": sys.argv, "started_utc": datetime.now(timezone.utc).isoformat(),
        "repetitions": args.repetitions, "statement_seed": args.statement_seed,
        "terminal_profile": args.terminal_profile, "new_builds": 0,
        "scope": "Experimental synthetic recursion and complete submission; not ZisK execution or a security certificate.",
    })
    recorder = Path(__file__).resolve().parent / "rebuild" / "run_local_stage.py"
    receipts = []

    def invoke(name, argv, succeeds=True):
        need(record(executable) == {k: provenance["executable"][k] for k in ("bytes", "sha256")},
             "bridge executable changed")
        receipt = root / name
        command = [sys.executable, "-B", str(recorder), "--receipt", str(receipt),
                   "--cwd", str(root), "--snapshot", str(Path(__file__).resolve()),
                   "--env", "RAYON_NUM_THREADS=8", "--", str(executable), *map(str, argv)]
        result = subprocess.run(command, check=False)
        outcome = read_json(receipt / "result.json")
        need((result.returncode == 0) == succeeds
             and (outcome["exit_status"] == 0) == succeeds,
             f"unexpected result for {name}; see {receipt}")
        for path, expected in outcome["files"].items():
            need(record(relative_path(receipt, path)) == expected,
                 f"command receipt payload mismatch: {name}/{path}")
        cmd = read_json(receipt / "command.json")
        need(cmd["executable_sha256"] == provenance["executable"]["sha256"],
             "recorded executable mismatch")
        need(record(executable)["sha256"] == provenance["executable"]["sha256"],
             "bridge executable changed during invocation")
        if not succeeds:
            need("Plonky2 bridge:" in (receipt / "stderr.log").read_text(),
                 f"negative case did not return a controlled error: {name}")
        receipts.append({"name": name, "expected_success": succeeds,
                         "exit_status": outcome["exit_status"],
                         "result_sha256": sha(receipt / "result.json")})
        return receipt

    generated = root / "generated"
    invoke("generate", ["--synthetic", "--repetitions", args.repetitions,
                         "--statement-seed", args.statement_seed, "--standard-rounds", 2,
                         "--terminal-profile", args.terminal_profile, "--out", generated])
    report = read_json(generated / "report.json")
    need(report["actual_zisk_proof"] is False and report["public_mutations_rejected"] == 68,
         "incorrect proof scope or missing public-input checks")
    need(report["terminal_profile"] == args.terminal_profile, "terminal profile changed")
    need(report["synthetic_fixture"]["repetitions"] == args.repetitions
         and report["synthetic_fixture"]["statement_seed"] == args.statement_seed,
         "synthetic source parameters changed")
    need(report["standard_rounds"] == 2, "unexpected recursion schedule")
    for encoding, filename in (("raw", "final.proof.bin"), ("compact", "final.compact.bin"),
                               ("verifier", "final.verifier.bin")):
        actual = record(generated / filename)
        need(actual["bytes"] == report["artifacts"][f"{encoding}_bytes"]
             and actual["sha256"] == report["artifacts"][f"{encoding}_sha256"],
             f"generated artifact mismatch: {filename}")
    stages = report["stages"]
    need([stage["stage"] for stage in stages] == ["leaf", "standard_1", "standard_2", "high_rate", "final"],
         "unexpected recursion stage inventory")
    for stage in stages:
        need(stage["public_inputs"] == 68, "public-input count changed")
        for encoding in ("raw", "compact"):
            need(stage[f"{encoding}_bytes"] == stage[f"{encoding}_breakdown"]["total"],
                 "stage byte accounting mismatch")
        need(stage["compact_bytes"] <= stage["compact_upper_bound"]["breakdown"]["total"],
             "stage exceeds derived compact bound")
    stats = report["submission"]
    actual_submission = check_submission(stats, generated / "final.submission.bin",
                                         report["artifacts"]["compact_bytes"], args.terminal_profile)
    data = (generated / "final.submission.bin").read_bytes()
    check_header(data)
    statement = (generated / "statement.bin").read_bytes()
    need(len(statement) == STATEMENT_BYTES and data[HEADER_BYTES:BODY_OFFSET] == statement,
         "embedded statement differs from generated statement")
    need(stats["complete_bound_bytes"] == stages[-1]["compact_upper_bound"]["breakdown"]["total"]
         - PUBLIC_BYTES + BODY_OFFSET, "complete bound differs from stock bound and exact framing")
    trusted = report["artifacts"]["verifier_sha256"]
    need(stats["verifier_sha256"] == trusted
         and stats["verifier_bytes"] == report["artifacts"]["verifier_bytes"]
         and stats["reconstructed_stock_sha256"] == report["artifacts"]["compact_sha256"],
         "generation submission does not reconstruct its stock proof")
    write_json(root / "trusted-synthetic-registration.json", {
        "verifier_sha256": trusted, "executable_sha256": provenance["executable"]["sha256"],
        "origin": "Synthetic circuit generated by this recorded executable; not a digest supplied by the proof.",
        "application_registration": False,
    })
    public = root / "public-only"
    public.mkdir()
    for name in sorted(PUBLIC_FILES):
        copy_checked(generated / name, public / name)
    need({path.name for path in public.iterdir()} == PUBLIC_FILES,
         "public replay must contain exactly submission and verifier data")

    def replay_args(directory, digest=trusted):
        return ["--synthetic", "--verify-only", directory, "--submission-only",
                "--trusted-verifier-sha256", digest]

    receipt = invoke("public-replay", replay_args(public))
    replay = read_json(receipt / "stdout.log")
    need(replay["verified"] is True and replay["submission_only"] is True,
         "submission-only replay did not verify")
    replay_stats = replay["submission"]
    for key in STAT_KEYS:
        need(replay_stats[key] == stats[key], f"submission replay statistic mismatch: {key}")
    need(replay_stats["verifier_sha256"] == trusted
         and replay_stats["verifier_bytes"] == report["artifacts"]["verifier_bytes"]
         and replay_stats["reconstructed_stock_sha256"] == report["artifacts"]["compact_sha256"],
         "public replay reconstructed a different stock proof or verifier")
    check_submission(replay_stats, public / "final.submission.bin",
                     report["artifacts"]["compact_bytes"], args.terminal_profile)
    expected = root / "expected-statements"
    expected.mkdir()
    write_bytes(expected / "matching.bin", statement)
    changed_statement = bytearray(statement)
    changed_statement[208] ^= 1
    write_bytes(expected / "different.bin", changed_statement)
    invoke("matching-external-statement", replay_args(public)
           + ["--statement", expected / "matching.bin"])

    mutations = (("bad-magic", 0), ("bad-version", 7), ("bad-package-id", 8),
                 ("bad-reserved", 52), ("bad-body-length", 40), ("bad-statement-length", 48),
                 ("trailing-body", None), ("bad-body", BODY_OFFSET),
                 ("bad-embedded-statement", BODY_OFFSET - 1))
    for name, offset in mutations:
        case = root / name
        case.mkdir()
        copy_checked(public / "final.verifier.bin", case / "final.verifier.bin")
        changed = bytearray(data)
        if offset is None:
            changed.append(0)
        else:
            changed[offset] ^= 1
        write_bytes(case / "final.submission.bin", changed)
        invoke(name + "-replay", replay_args(case), succeeds=False)
    wrong_digest = ("0" if trusted[0] != "0" else "1") + trusted[1:]
    invoke("wrong-trusted-key-replay", replay_args(public, wrong_digest), succeeds=False)
    invoke("wrong-external-statement-replay", replay_args(public)
           + ["--statement", expected / "different.bin"], succeeds=False)
    # The immutable two-file directory remains the complete positive replay input.
    need({path.name for path in public.iterdir()} == PUBLIC_FILES, "public replay files changed")
    for name in PUBLIC_FILES:
        need(record(public / name) == record(generated / name), "public replay artifact changed")
    summary = {
        "scope": "Experimental synthetic native-source full recursion and complete submission; not a ZisK application proof or security certificate.",
        "repetitions": args.repetitions, "statement_seed": args.statement_seed,
        "terminal_profile": args.terminal_profile,
        "source": report["compiler"], "synthetic_fixture": report["synthetic_fixture"],
        "stages": stages, "submission": stats,
        "complete_submission_codec_implemented": True,
        "submission_scope": "60-byte header + 209-byte embedded statement + compact proof body; externally registered verifier data excluded.",
        "fresh_two_file_submission_replay": True, "public_replay_files": sorted(PUBLIC_FILES),
        "reconstructed_stock_sha256": replay_stats["reconstructed_stock_sha256"],
        "measured_within_derived_bound": True,
        "required_maximum_bytes": 40_000 if args.terminal_profile == "size37-v1" else None,
        "maximum_applies_to_measured_and_derived_bound": args.terminal_profile == "size37-v1",
        "public_words": 68, "public_mutations_rejected": 68,
        "matching_external_statement_verified": True, "negative_replays": len(mutations) + 2,
        "commands": receipts, "provenance": provenance, "off_machine_backup": False,
        "timing_is_not_a_result": True,
    }
    write_json(root / "summary.json", summary)
    files = []
    for path in sorted(root.rglob("*")):
        need(not path.is_symlink(), f"unexpected artifact symlink: {path}")
        if path.is_file():
            files.append({"path": path.relative_to(root).as_posix(), **record(path)})
    for entry in files:
        need(record(root / entry["path"]) == {k: entry[k] for k in ("bytes", "sha256")},
             "final payload readback mismatch")
    write_json(root / "MANIFEST.json", {"status": "sealed_after_payload_readback",
               "algorithm": "sha256", "files": files, "failed_marker_overrides_seal": True})
    print(json.dumps({"out": str(root), "submission_bytes": actual_submission["bytes"],
                      "verified": True, "manifest_sha256": sha(root / "MANIFEST.json")}))


if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        if ACTIVE_RUN_ROOT is not None:
            write_json(ACTIVE_RUN_ROOT / "FAILED.json", {
                "status": "failed", "error": str(error),
                "overrides_intermediate_success_receipts_and_seal": True,
            })
        raise
