"""Explicit, resumable stages for the registered local Poseidon2 ZisK leaf.

This helper never builds the prover or chooses an alternative key/profile. The
root scheduler runs one stage at a time. Commands and input hashes are retained
by run_local_stage.py; incomplete stages are never silently reused. A fresh
program setup derives the program key before proving. CLI verification binds
the setup key; the separate SDK extractor binds setup, program, and statement.
Upstream program-setup also builds its three assembly helper binaries, even
when the later proof uses the Rust emulator; inherit the bounded build PATH.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
from wrapper_receipts import check_inventory, copy_verified, inventory, json_new, outside_git, sha

TOOLS = Path(__file__).resolve().parent
P = 0xFFFFFFFF00000001
ZISK = "306a9c934ba4947b1d586d69b67120f8b4c41466"
PROOFMAN = "8db05c95d94d40ddb08547afc6b96d36a541a869"
R1CS = "3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b"
SETUP = [3795851652538957237, 5482180048222491576, 7011666722213697539, 10203834865783479730]
PROGRAM = [7911411177648668813, 16761123016192122323, 13820942459597082426, 11277076215552319719]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def metadata(path, limit=1024 * 1024):
    with Path(path).open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, f"oversized metadata: {path}")
    return json.loads(data)


def file_record(path):
    path = Path(path).resolve(strict=True)
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}


def check_record(record):
    path = Path(record["path"])
    require(path.stat().st_size == record["bytes"] and sha(path) == record["sha256"],
            f"recorded input changed: {path}")
    return path


def read_key(path):
    limbs = metadata(path, 4096)
    require(isinstance(limbs, list) and len(limbs) == 4, "key must have four limbs")
    require(all(type(x) is int or isinstance(x, str) and re.fullmatch(r"[0-9]+", x) for x in limbs),
            "key limbs must be unsigned integers")
    limbs = [int(x) for x in limbs]
    require(all(0 <= x < P for x in limbs), "noncanonical key")
    return limbs


@contextlib.contextmanager
def exclusive(work):
    import fcntl
    # Same Linux benchmark lock as the frozen wrapper runner. Root also
    # serializes Windows/WSL work; a flock does not lock a Windows byte range.
    handles = []
    try:
        for path in [Path("/tmp/hypercat-benchmark.lock"), work / ".leaf.lock"]:
            handle = path.open("a+b")
            handles.append(handle)
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield
    finally:
        for handle in reversed(handles):
            handle.close()


def prepare(args):
    work = outside_git(args.work)
    require(not work.exists(), "prepare requires a new private work directory")
    required = ["cli", "zisk_source", "zisk_home", "proving_key", "setup_key", "setup_receipt",
                "elf", "guest_input", "statement", "monad_source", "profile"]
    require(all(getattr(args, key) is not None for key in required),
            "prepare requires all explicit input paths, including setup-receipt")
    paths = {key: getattr(args, key).resolve(strict=True) for key in required}
    revision = subprocess.check_output(["git", "-C", str(paths["zisk_source"]), "rev-parse", "HEAD"], text=True).strip()
    require(revision == ZISK, "ZisK source HEAD differs from registration")
    profile = metadata(paths["profile"])
    require(profile["zisk_revision"] == ZISK and profile["proofman_revision"] == PROOFMAN,
            "profile revision differs")
    require(profile["r1cs_sha256"] == R1CS and profile["hash_family"] == "Poseidon2"
            and profile["proof_kind"] == "VadcopFinal", "profile relation differs")
    require([int(x) for x in profile["expected_setup_key_decimal"]] == SETUP
            and [int(x) for x in profile["expected_program_key_decimal"]] == PROGRAM,
            "profile keys differ from original registration")
    require(read_key(paths["setup_key"]) == SETUP, "actual setup key differs from registration")
    require(paths["statement"].stat().st_size == 209, "statement must have 209 bytes")
    require(paths["setup_key"].is_relative_to(paths["proving_key"]),
            "setup key must come from the actual proving-key directory")
    global_info = paths["proving_key"] / "pilout.globalInfo.json"
    require(metadata(global_info)["hash"].lower() == "poseidon2", "proving key is not Poseidon2")
    work.mkdir(parents=True, mode=0o700)
    copies = {}
    for name, filename in [("elf", "guest.elf"), ("guest_input", "guest-input.bin"),
                           ("statement", "expected-statement.bin"), ("profile", "profile.json"),
                           ("setup_receipt", "setup-validation-receipt.json")]:
        target = work / "inputs" / filename
        copy_verified(paths[name], target)
        copies[name] = file_record(target)
    # CLI VerifyCmd reads u64 JSON numbers, unlike the SDK which also accepts strings.
    json_new(work / "inputs/setup-key.json", SETUP)
    copies["setup_key"] = file_record(work / "inputs/setup-key.json")
    source_files = ["cli/src/commands/dev/program_setup.rs", "cli/src/commands/dev/prove.rs",
                    "cli/src/commands/user/verify.rs", "rom-setup/src/rom_merkle.rs", "rom-setup/src/utils.rs",
                    "rom-setup/src/asm_setup.rs"]
    sources = []
    for name in source_files:
        target = work / "sources/zisk" / name
        copy_verified(paths["zisk_source"] / name, target)
        sources.append(file_record(target))
    script_records = [file_record(TOOLS / name) for name in
                      ["zisk_leaf_local.py", "run_local_stage.py", "wrapper_receipts.py"]]
    json_new(work / "config.json", {
        "format": "registered-zisk-local-leaf-v1", "zisk_revision": revision,
        "proofman_revision": PROOFMAN, "files": copies,
        "actual_setup_key": file_record(paths["setup_key"]), "global_info": file_record(global_info),
        "cli": file_record(paths["cli"]), "scripts": script_records, "source_snapshots": sources,
        "paths": {key: str(paths[key]) for key in ["zisk_source", "zisk_home", "proving_key", "monad_source"]},
        "cache": str(work / "program-cache"), "proof": str(work / "vadcop-final.proof"),
        "environment": {"ZISK_HOME": str(paths["zisk_home"]), "ZISK_CACHE_DIR": str(work / "program-cache"),
                        "OMP_NUM_THREADS": str(args.threads), "RAYON_NUM_THREADS": str(args.threads)},
        "max_witness_stored": 1, "max_witness_stored_semantics": "backend retained-witness count; CLI byte help is stale",
        "emulator": "Rust", "setup_receipt_role": "recorded upstream validation evidence; no generic schema attestation here",
        "original_elf_bytes_reproduced": sha(paths["elf"]) == profile["elf_sha256"],
        "program_key_must_be_rederived_and_match": True, "off_machine_backup": False})
    print(json.dumps({"prepared": str(work), "next": "setup"}))


def load(work):
    config = metadata(work / "config.json")
    for item in [*config["files"].values(), config["cli"], config["actual_setup_key"], config["global_info"],
                 *config["scripts"], *config["source_snapshots"]]:
        check_record(item)
    return config


def run(work, config, name, command, snapshots=(), rejection=None):
    receipt = work / "commands" / name
    require(not receipt.exists(), f"stage already attempted: {receipt}; inspect retained logs, do not overwrite")
    argv = [sys.executable, "-B", str(TOOLS / "run_local_stage.py"), "--receipt", str(receipt),
            "--cwd", config["paths"]["monad_source"], "--snapshot", str(Path(__file__)),
            "--snapshot", str(work / "config.json")]
    for path in snapshots:
        argv += ["--snapshot", str(path)]
    for name, value in config["environment"].items():
        argv += ["--env", f"{name}={value}"]
    code = subprocess.run([*argv, "--", *map(str, command)], check=False).returncode
    result = metadata(receipt / "result.json")
    require(code == result["exit_status"], "recorder and child exit codes disagree")
    if rejection is None:
        require(code == 0, f"stage failed; inspect {receipt}")
    else:
        error = (receipt / "stderr.log").read_text(errors="replace")
        require(code == 1 and rejection in error, f"not the expected binding rejection; inspect {receipt}")
    return receipt


def completed(work, name):
    record = metadata(work / f"{name}.json")
    for item in record.get("files", []):
        check_record(item)
    return record


def save(work, name, files, **extra):
    json_new(work / f"{name}.json", {"files": [file_record(path) for path in files], **extra})


def stage(args):
    work = outside_git(args.work).resolve(strict=True)
    config = load(work)
    cli = Path(config["cli"]["path"])
    inputs = {key: Path(value["path"]) for key, value in config["files"].items()}
    setup = inputs["setup_key"]
    program = work / "inputs/program-key.json"
    statement = inputs["statement"]
    proof = Path(config["proof"])
    cache = Path(config["cache"])
    with exclusive(work):
        if args.stage == "setup":
            require(not cache.exists(), "program setup must use a new, empty cache")
            receipt = run(work, config, "setup", [cli, "program-setup", "--elf", inputs["elf"],
                          "--proving-key", config["paths"]["proving_key"], "--output-dir", cache])
            keys = list(cache.glob("*_poseidon2_2_4.verkey.bin"))
            require(len(keys) == 1, "fresh cache must contain exactly one Poseidon2 program key")
            require(keys[0].stat().st_size == 32, "fresh program key must have four u64 limbs")
            derived = list(struct.unpack("<4Q", keys[0].read_bytes()))
            require(derived == PROGRAM, "fresh program key differs from original registration; stop")
            json_new(program, derived)
            save(work, "setup", [keys[0], program, receipt / "result.json"],
                 cache_inventory=inventory(cache), key_origin="fresh program-setup output, before proof")
        elif args.stage == "prove":
            setup_receipt = completed(work, "setup")
            check_inventory(cache, setup_receipt["cache_inventory"])
            require(not proof.exists(), "proof output already exists")
            receipt = run(work, config, "prove", [cli, "prove", "--elf", inputs["elf"],
                          "--inputs", inputs["guest_input"], "--proving-key", config["paths"]["proving_key"],
                          "--output", proof, "--verify-proofs", "--minimal-memory", "--max-witness-stored", "1"])
            require(proof.is_file() and proof.stat().st_size > 0, "CLI produced no proof")
            save(work, "prove", [proof, receipt / "result.json"])
        elif args.stage == "verify":
            completed(work, "prove")
            receipt = run(work, config, "verify", [cli, "verify", "--proof", proof, "--setup-vk", setup])
            save(work, "verify", [proof, setup, receipt / "result.json"],
                 scope="independent CLI verification against actual registered setup key; program checked at extraction")
        elif args.stage == "extract":
            completed(work, "verify")
            completed(work, "setup")
            require(args.extractor is not None, "extract requires the independently built SDK extractor")
            extractor = args.extractor.resolve(strict=True)
            receipt = run(work, config, "extract", [extractor, proof, setup, program, statement, work / "extracted"])
            report = metadata(work / "extracted/report.json")
            require(report.get("cryptographic_verification") is True and report.get("stage") == "VadcopFinal"
                    and report.get("hash") == "Poseidon2", "SDK did not establish the required proof kind")
            save(work, "extract", [extractor, proof, work / "extracted/report.json", work / "extracted/publics.bin",
                 work / "extracted/generator-input.bin", receipt / "result.json"], extractor=file_record(extractor))
        elif args.stage == "negative-bindings":
            extracted = completed(work, "extract")
            extractor = check_record(extracted["extractor"])
            negative = work / "negative-bindings"
            negative.mkdir(mode=0o700)
            wrong_setup, wrong_program = SETUP.copy(), PROGRAM.copy()
            wrong_setup[0] = (wrong_setup[0] + 1) % P
            wrong_program[0] = (wrong_program[0] + 1) % P
            json_new(negative / "setup.json", wrong_setup)
            json_new(negative / "program.json", wrong_program)
            wrong_statement = bytearray(statement.read_bytes())
            wrong_statement[0] ^= 1
            with (negative / "statement.bin").open("xb") as output:
                output.write(wrong_statement)
            cases = [("setup", negative / "setup.json", program, statement,
                      "upstream verification against the pinned setup and program keys failed"),
                     ("program", setup, negative / "program.json", statement, "program key mismatch"),
                     ("statement", setup, program, negative / "statement.bin", "output slot 0 differs from statement")]
            receipts = []
            for name, s, p, t, rejection in cases:
                output = negative / (name + "-unexpected-output")
                receipt = run(work, config, "reject-" + name, [extractor, proof, s, p, t, output], rejection=rejection)
                require(not output.exists(), "negative binding created accepted extraction output")
                receipts.append(receipt / "result.json")
            save(work, "negative-bindings", receipts + [negative / "setup.json", negative / "program.json", negative / "statement.bin"],
                 cases=[case[0] for case in cases], matched_specific_rejection=True)
        elif args.stage == "raw-witness":
            completed(work, "negative-bindings")
            completed(work, "extract")
            require(all(getattr(args, key) is not None for key in ["library", "dat", "r1cs", "manifest"]),
                    "raw-witness requires explicit matched library/dat/r1cs/manifest")
            artifacts = {key: getattr(args, key).resolve(strict=True) for key in ["library", "dat", "r1cs", "manifest"]}
            require(sha(artifacts["r1cs"]) == R1CS, "generated R1CS differs from original registration")
            raw = work / "raw-witness"
            raw.mkdir(mode=0o700)
            receipt = run(work, config, "raw-witness", [sys.executable, "-B", "-m", "zkvm.wrapper.tools.raw_witness",
                          artifacts["library"], artifacts["dat"], artifacts["r1cs"], artifacts["manifest"],
                          work / "extracted/report.json", work / "extracted/generator-input.bin", raw / "raw-witness.bin"],
                          snapshots=[artifacts["manifest"], Path(config["paths"]["monad_source"]) / "zkvm/wrapper/tools/raw_witness/__main__.py"])
            report = metadata(receipt / "stdout.log")
            require(report.get("wire_count") == 336368 and report.get("input_words") == 46240,
                    "raw generator shape differs from registration")
            copy_verified(receipt / "stdout.log", raw / "generator-report.json")
            save(work, "raw-witness", [raw / "raw-witness.bin", raw / "generator-report.json", receipt / "result.json", *artifacts.values()],
                 source_equations_validated=False, next="phase1_acceptance.py with preserved source validator")
    print(json.dumps({"stage": args.stage, "completed": str(work / f"{args.stage}.json")}))


def main():
    os.umask(0o077)
    require(sys.platform.startswith("linux"), "leaf setup/proving/raw library require the Linux environment")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "setup", "prove", "verify", "extract", "negative-bindings", "raw-witness"])
    parser.add_argument("--work", type=Path, required=True)
    for name in ["cli", "zisk-source", "zisk-home", "proving-key", "setup-key", "setup-receipt", "elf", "guest-input",
                 "statement", "monad-source", "profile", "extractor", "library", "dat", "r1cs", "manifest"]:
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    require(args.threads > 0, "threads must be positive")
    prepare(args) if args.stage == "prepare" else stage(args)


if __name__ == "__main__":
    main()
