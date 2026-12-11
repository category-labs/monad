"""Fixed registration and portable fresh-CLI setup evidence for one rebuilt guest.

These are explicit registration constants, not values adopted from a proof or
receipt. Receipts record local execution provenance; they are not signatures.
The original setup key, R1CS and wrapper protocol remain unchanged.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import struct

REGISTRATION_ID = "monad-zisk-l2-guest-rebuild-20261203-5d10ee33b030"
ELF_SHA = "5d10ee33b030d2a8f3e2c407ed5fb754577c8f7bfe4e3fa1d4db2440051356a8"
ELF_BYTES = 20311520
ELF_BLAKE3 = "aa8831e5782eed592129f897a261ce525741275157b4422fc43805efd4eb9b0e"
PROGRAM = [8194579440936376595, 16253681800075274608, 3966714102746242643, 12563738594351712436]
OLD_PROGRAM = [7911411177648668813, 16761123016192122323, 13820942459597082426, 11277076215552319719]
OLD_ELF_SHA = "e69f8f7f1e94a4a9def66b94a2d46371344d9a0517b4370cb875c7550bf9609f"
R1CS_SHA = "3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b"
SETUP = [3795851652538957237, 5482180048222491576, 7011666722213697539, 10203834865783479730]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    with Path(path).open("rb") as stream:
        data = stream.read(16 * 1024 * 1024 + 1)
    require(len(data) <= 16 * 1024 * 1024, "oversized registration metadata")
    return json.loads(data)


def check_record(path, record):
    require(path.is_file() and path.stat().st_size == record["bytes"]
            and sha(path) == record["sha256"], f"changed recorded artifact: {path}")


def validate_registration(profile, elf=None):
    profile = Path(profile)
    value = read_json(profile)
    expected = {"registration_id": REGISTRATION_ID, "elf_sha256": ELF_SHA,
                "elf_bytes": ELF_BYTES, "r1cs_sha256": R1CS_SHA,
                "hash_family": "Poseidon2", "proof_kind": "VadcopFinal",
                "expected_program_key_decimal": list(map(str, PROGRAM)),
                "expected_setup_key_decimal": list(map(str, SETUP))}
    for key, item in expected.items():
        require(value.get(key) == item, f"rebuilt guest registration mismatch: {key}")
    if elf is not None:
        elf = Path(elf)
        require(elf.stat().st_size == ELF_BYTES and sha(elf) == ELF_SHA,
                "ELF is not the exact newly registered guest")
    return value


def official_setup_evidence(leaf, profile):
    """Recheck relocated files without following historical absolute WSL paths."""
    leaf, profile = Path(leaf), Path(profile)
    validate_registration(profile, leaf / "inputs/guest.elf")
    config = read_json(leaf / "config.json")
    require(config.get("registration_id") == REGISTRATION_ID, "leaf config registration differs")
    require(config.get("format") == "registered-zisk-local-leaf-v1", "unexpected leaf configuration")
    for key, name in [("profile", "profile.json"), ("elf", "guest.elf"),
                      ("statement", "expected-statement.bin"), ("setup_key", "setup-key.json"),
                      ("setup_receipt", "setup-validation-receipt.json")]:
        check_record(leaf / "inputs" / name, config["files"][key])
    require(sha(profile) == config["files"]["profile"]["sha256"], "official setup used a different profile")
    require(read_json(leaf / "inputs/setup-key.json") == SETUP, "official setup key differs")
    setup = read_json(leaf / "setup.json")
    require(setup.get("registration_id") == REGISTRATION_ID, "setup registration differs")
    require(setup.get("key_origin") == "fresh program-setup output, before proof", "not a fresh setup stage")
    directory = leaf / "commands/setup"
    result, command = read_json(directory / "result.json"), read_json(directory / "command.json")
    require(result.get("exit_status") == 0, "official program setup did not succeed")
    for name, record in result["files"].items():
        require(name in {"stdout.log", "stderr.log", "resources.txt", "command.json", "process.json"},
                "unexpected command receipt member")
        check_record(directory / name, record)
    require("command.json" in result["files"], "setup command was not hash-bound")
    expected_command = [config["cli"]["path"], "program-setup", "--elf", config["files"]["elf"]["path"],
                        "--proving-key", config["paths"]["proving_key"], "--output-dir", config["cache"]]
    require(command.get("argv") == expected_command, "recorded command is not the required official program setup")
    require(command.get("executable_sha256") == config["cli"]["sha256"], "setup CLI hash differs")
    keys = list((leaf / "program-cache").glob("*_poseidon2_2_4.verkey.bin"))
    require(len(keys) == 1 and keys[0].stat().st_size == 32, "expected exactly one fresh binary program key")
    require(list(struct.unpack("<4Q", keys[0].read_bytes())) == PROGRAM, "official program key differs from fixed registration")
    require(read_json(leaf / "inputs/program-key.json") == PROGRAM, "program-key JSON differs")
    # The setup completion record must bind the actual key, its JSON and the successful command result.
    actual = {keys[0].name: keys[0], "program-key.json": leaf / "inputs/program-key.json",
              "result.json": directory / "result.json"}
    records = setup.get("files", [])
    require(len(records) == len(actual), "incomplete setup completion record")
    seen = set()
    for record in records:
        name = record["path"].replace("\\", "/").rsplit("/", 1)[-1]
        require(name in actual and name not in seen, "unexpected or duplicate setup artifact")
        check_record(actual[name], record)
        seen.add(name)
    return {"format": "rebuilt-guest-official-program-setup-v1", "registration_id": REGISTRATION_ID,
            "official_fresh_program_setup_matches": True, "profile_sha256": sha(profile),
            "elf_sha256": ELF_SHA, "elf_bytes": ELF_BYTES, "program_key_decimal": list(map(str, PROGRAM)),
            "original_setup_key_matches": True, "statement_sha256": sha(leaf / "inputs/expected-statement.bin"),
            "config_sha256": sha(leaf / "config.json"), "setup_receipt_sha256": sha(leaf / "setup.json"),
            "command_sha256": sha(directory / "command.json"), "result_sha256": sha(directory / "result.json"),
            "program_key_binary_sha256": sha(keys[0]), "program_key_json_sha256": sha(leaf / "inputs/program-key.json"),
            "provenance_scope": "Local recorded successful CLI execution and hash-bound artifacts; not a signature or independent proof of execution."}


def require_official_setup(leaf, profile):
    evidence = official_setup_evidence(leaf, profile)
    receipt = Path(leaf) / "official-program-setup-crosscheck.json"
    require(read_json(receipt) == evidence, "official setup cross-check receipt differs from actual artifacts")
    return evidence
