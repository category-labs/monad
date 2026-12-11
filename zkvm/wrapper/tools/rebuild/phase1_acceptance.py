"""Finalize regenerated private Phase 1 inputs for the frozen wrapper runner.

This checks the pinned registration, actual artifact hashes, verified-extraction
receipt, complete public mapping, canonical raw witness, and an independently
executed source-equation validation receipt. It does not relabel raw generation
as proof verification or issue a new program/setup registration.

Use --source-validator for the existing monad-zisk-relation acceptance binary,
or --source-validation-receipt for its already-produced private receipt. That
binary checks every ordinary/custom equation, lowered gate/copy equations and
negative cases; it generates no SNARK. Root schedules its execution exclusively.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import shutil
import sys
import uuid

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from r1cs_census import BoundedReader, read_header, read_sections

P = 0xFFFFFFFF00000001
R1CS_SHA = "3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b"
RELATION_SHA = "15f548b97be1711506a514c1feea4bf1b3714b4497e9935ea80f3f815b7e5da9"
FLAG_MAP_SHA = "2d9ed27942f6cd9e4d79e44c52b2e525f04e829e073f693d017a8c1b62a2d6b9"
ZISK_PIN = "306a9c934ba4947b1d586d69b67120f8b4c41466"
PROOFMAN_PIN = "8db05c95d94d40ddb08547afc6b96d36a541a869"
SETUP = [3795851652538957237, 5482180048222491576, 7011666722213697539, 10203834865783479730]
PROGRAM = [7911411177648668813, 16761123016192122323, 13820942459597082426, 11277076215552319719]
FAMILIES = {"CMul": 8524, "CustPoseidon2_16": 2430, "EvPol4": 756,
            "FFT4": 1536, "Poseidon2_16": 1446, "SelectValueArity4": 2052, "TreeSelector4": 1458}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_bounded(path, limit):
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, f"input exceeds limit: {path}")
    return data


def metadata(path):
    value = json.loads(read_bounded(path, 128 * 1024))
    require(isinstance(value, dict), f"expected object: {path}")
    return value


def digest_field(value, key):
    result = value.get(key)
    require(isinstance(result, str) and re.fullmatch("[0-9a-f]{64}", result), f"invalid digest field {key}")
    return result


def private_path(path):
    result = path.expanduser().resolve()
    require(not any((parent / ".git").exists() for parent in (result, *result.parents)),
            "Phase 1 output must be outside Git")
    return result


def write_new(path, value):
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())


def canonical_words(path, count):
    data = read_bounded(path, count * 8)
    require(len(data) == count * 8, f"word count differs from registration: {path.name}")
    words = struct.unpack(f"<{count}Q", data)
    require(all(word < P for word in words), f"noncanonical Goldilocks word in {path.name}")
    return words


def key_file(path, expected):
    values = json.loads(read_bounded(path, 4096))
    require(isinstance(values, list) and len(values) == 4, "key must have four limbs")
    result = []
    for value in values:
        require((type(value) is int and value >= 0) or
                (isinstance(value, str) and bool(re.fullmatch("[0-9]+", value))),
                "key limb must be an unsigned decimal integer")
        result.append(int(value))
    require(result == expected, "key differs from the original registered key")


def validate_source_receipt(path, raw, statement):
    receipt = metadata(path)
    require(digest_field(receipt, "private_raw_witness_sha256") == sha(raw), "source validator checked a different raw witness")
    require(digest_field(receipt, "private_statement_sha256") == sha(statement), "source validator checked a different statement")
    report = receipt.get("public_report", {})
    expected = {"format": "monad-zisk-phase2-relation-v1", "r1cs_sha256": R1CS_SHA,
                "relation_sha256": RELATION_SHA, "raw_wires": 336368,
                "ordinary_constraints_checked": 167454, "custom_applications_checked": 18202,
                "domain_rows": 1 << 24, "compiled_gate_and_copy_validation": True,
                "outer_proof_generated": False}
    for name, value in expected.items():
        require(report.get(name) == value, f"source validator did not establish {name}")
    require({name: info["applications"] for name, info in report.get("custom_rows", {}).items()} == FAMILIES,
            "source validator custom-gate census differs")
    negatives = {"all_68_expected_public_values", "constant", "leaf_flag", "gate_preserving_copy_mutation"}
    negatives.update(name + "_output_cell" for name in FAMILIES)
    require(negatives <= set(report.get("negative_cases", [])), "source validator rejection checks are incomplete")


def main():
    os.umask(0o077)
    registered = Path(__file__).resolve().parents[2] / "results/phase1"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase1", type=Path, required=True)
    parser.add_argument("--profile", type=Path, default=registered / "profile.json")
    parser.add_argument("--registered-flag-map", type=Path, default=registered / "leaf-flag-map.json")
    parser.add_argument("--setup-key", type=Path, required=True)
    parser.add_argument("--program-key", type=Path, required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    sources = parser.add_mutually_exclusive_group(required=True)
    sources.add_argument("--source-validator", type=Path)
    sources.add_argument("--source-validation-receipt", type=Path)
    args = parser.parse_args()
    root = private_path(args.phase1).resolve(strict=True)
    raw_dir = root / "monad-l2-proof-poseidon2/raw-witness"
    raw = raw_dir / "raw-witness.bin"
    output = raw_dir / "raw-witness-receipt.json"
    require(not output.exists(), "accepted raw receipt already exists; do not overwrite it")
    profile = metadata(args.profile)
    expected_profile = {"r1cs_sha256": R1CS_SHA, "zisk_revision": ZISK_PIN,
                        "proofman_revision": PROOFMAN_PIN, "leaf_flag_raw_wire": 85,
                        "hash_family": "Poseidon2", "proof_kind": "VadcopFinal", "leaf_flag": 1,
                        "public_words": 69, "application_bytes": 209, "application_output_slots": 64}
    for key, value in expected_profile.items():
        require(profile.get(key) == value, f"unregistered profile field {key}")
    require(profile.get("expected_setup_key_decimal") == list(map(str, SETUP)), "registered setup limbs changed")
    require(profile.get("expected_program_key_decimal") == list(map(str, PROGRAM)), "registered program limbs changed")
    key_file(args.setup_key, SETUP)
    key_file(args.program_key, PROGRAM)
    export = root / "final-compressed-export"
    manifest_path = export / "circuit-artifacts.json"
    manifest = metadata(manifest_path)
    require(manifest.get("hash") == "Poseidon2" and manifest.get("proofman_revision") == PROOFMAN_PIN,
            "frontend manifest differs from the pinned Poseidon2 backend")
    for name in ["generated_verifier", "generated_template", "generated_cpp", "library", "dat", "r1cs"]:
        description = manifest["artifacts"][name]
        file = (export / description["path"]).resolve(strict=True)
        require(file.is_relative_to(export.resolve()), "frontend artifact escapes its export")
        require(sha(file) == digest_field(description, "sha256"), f"actual frontend artifact differs: {name}")
        if name in {"library", "dat", "r1cs"}:
            require(manifest.get(name + "_sha256") == description["sha256"],
                    f"frontend manifest digest aliases disagree: {name}")
    r1cs = export / "build/vadcop_final_compressed.r1cs"
    require(sha(r1cs) == R1CS_SHA == manifest.get("r1cs_sha256"), "actual R1CS differs from registration")
    with r1cs.open("rb") as stream:
        sections = read_sections(stream)
        require(len(sections) == 5, "extended R1CS must have five sections")
        start, size = sections[1]
        header = read_header(BoundedReader(stream, start, size, "R1CS header"))
        for name, value in {"wire_count": 336368, "public_output_count": 68, "public_input_count": 0,
                            "private_input_count": 46240, "ordinary_constraint_count": 167454}.items():
            require(header[name] == value, f"R1CS header mismatch: {name}")
        start, size = sections[3]
        require(size == 336368 * 8, "wire-to-label map size changed")
        stream.seek(start)
        wire_map = stream.read(size)
    require(struct.unpack_from("<Q", wire_map, 85 * 8)[0] == 149629, "registered flag alias no longer names label149629")
    require(sha(args.registered_flag_map) == FLAG_MAP_SHA, "registered alias evidence changed")
    flag = metadata(args.registered_flag_map)
    require(flag["primary_r1cs_sha256"] == R1CS_SHA and flag["raw_witness_flag_wire"] == 85,
            "alias evidence has a different circuit or wire")
    require(hashlib.sha256(wire_map).hexdigest() == flag["primary_r1cs_wire_map_sha256"], "wire map differs from alias evidence")
    require(manifest["dat_sha256"] == flag["primary_dat_sha256"], "generated dat differs from the registered alias evidence")
    extracted = root / "monad-l2-proof-poseidon2/extracted"
    verification_path = extracted / "report.json"
    verification = metadata(verification_path)
    for name, value in {"cryptographic_verification": True, "stage": "VadcopFinal", "hash": "Poseidon2",
                        "leaf_flag": 1, "public_words": 69, "stark_words": 46240 - 69,
                        "statement_bytes": 209, "zisk_revision": ZISK_PIN}.items():
        require(verification.get(name) == value, f"original verifier receipt mismatch: {name}")
    statement_path = root / "monad-l2-fixture/expected-statement.bin"
    statement = read_bounded(statement_path, 209)
    require(len(statement) == 209, "statement length differs")
    for name, file in {"expected_setup_key_sha256": args.setup_key,
                       "expected_program_key_sha256": args.program_key,
                       "statement_sha256": statement_path,
                       "private_input_proof_sha256": args.proof,
                       "private_generator_input_sha256": extracted / "generator-input.bin",
                       "public_vector_sha256": extracted / "publics.bin"}.items():
        require(digest_field(verification, name) == sha(file), f"verified extraction provenance mismatch: {name}")
    expected_publics = (1, *PROGRAM, *struct.unpack("<64I", statement + bytes(47)))
    publics = canonical_words(extracted / "publics.bin", 69)
    require(publics == expected_publics, "all69 proof publics must match the independently supplied statement and program")
    generator_input = canonical_words(extracted / "generator-input.bin", 46240)
    require(generator_input[:69] == publics, "generator input changes verified public values")
    raw_words = canonical_words(raw, 336368)
    require(raw_words[0] == 1 and raw_words[85] == 1, "raw constant or leaf flag is not one")
    require(raw_words[1:69] == publics[1:], "raw witness changes registered public outputs")
    generator_path = raw_dir / "generator-report.json"
    generator = metadata(generator_path)
    for name, value in {"wire_count": 336368, "input_words": 46240, "public_output_count": 68,
                        "leaf_flag_signal_label": 69, "leaf_flag_wires": [], "semantic_validation": False}.items():
        require(generator.get(name) == value, f"raw generator report mismatch: {name}")
    normalized = generator.get("normalized_private_wires")
    require(type(normalized) is int and 0 <= normalized <= 336368 - 69, "invalid normalization count")
    native = metadata(root / "monad-l2-fixture/native-emulator-receipt.json")
    require(native.get("native_and_emulator_match") is True and native.get("compared_bytes") == 256,
            "native/emulator comparison is missing")
    require(native.get("statement_sha256") == sha(statement_path) and native.get("elf_sha256") == sha(args.elf),
            "native/emulator comparison describes different inputs")
    attempt = raw_dir / ("acceptance-v1." + uuid.uuid4().hex[:12])
    attempt.mkdir(mode=0o700)
    source_receipt = args.source_validation_receipt
    validator_record = None
    if args.source_validator:
        source_receipt = attempt / "source-validation.json"
        executable = attempt / ("source-validator.exe" if os.name == "nt" else "source-validator")
        shutil.copyfile(args.source_validator.resolve(strict=True), executable)
        executable.chmod(0o700)
        require(sha(executable) == sha(args.source_validator), "source validator copy failed read-back")
        command = [str(executable), str(r1cs), str(raw), str(statement_path),
                   str(args.profile.resolve()), str(source_receipt)]
        validator_record = {"argv": command, "binary_sha256": sha(args.source_validator)}
        write_new(attempt / "source-validator.command.json", validator_record)
        with (attempt / "source-validator.stdout.json").open("xb") as stdout, (attempt / "source-validator.log").open("xb") as stderr:
            subprocess.run(command, stdout=stdout, stderr=stderr, check=True)
    else:
        source_receipt = attempt / "source-validation.json"
        contents = read_bounded(args.source_validation_receipt, 128 * 1024)
        with source_receipt.open("xb") as stream:
            stream.write(contents)
        require(sha(source_receipt) == sha(args.source_validation_receipt), "source receipt copy failed read-back")
    validate_source_receipt(source_receipt, raw, statement_path)
    flag_path = root / "final-compressed-flag-map/leaf-flag-map.json"
    flag_path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    if flag_path.exists():
        require(sha(flag_path) == FLAG_MAP_SHA, "existing alias receipt differs from registration")
    else:
        with flag_path.open("xb") as stream:
            stream.write(args.registered_flag_map.read_bytes())
    require(sha(flag_path) == FLAG_MAP_SHA, "preserved alias evidence failed read-back")
    receipt = {"format": "monad-zisk-regenerated-raw-acceptance-v1",
               "raw_witness_sha256": sha(raw), "generator_report_sha256": sha(generator_path),
               "verification_receipt_sha256": sha(verification_path), "leaf_flag_map_sha256": sha(flag_path),
               "flag_value_matches": True, "flag_raw_wire": 85,
               "r1cs_sha256": R1CS_SHA, "profile_sha256": sha(args.profile),
               "frontend_manifest_sha256": sha(manifest_path), "source_validation_receipt_sha256": sha(source_receipt),
               "source_validation_receipt_path": str(source_receipt.resolve()),
               "source_validator": validator_record,
               "ordinary_constraints_checked": 167454, "custom_applications_checked": 18202,
               "canonical_raw_words": 336368, "raw_public_outputs_checked": 68,
               "statement_sha256": sha(statement_path), "elf_sha256": sha(args.elf),
               "historical_elf_bytes_match": sha(args.elf) == profile.get("elf_sha256"),
               "original_setup_and_program_keys_match": True,
               "original_proof_verification": "Checked the trusted pinned-SDK verification receipt and hashes of the actual proof, keys, statement and extracted input; this finalizer does not rerun the SDK verifier.",
               "alias_evidence": "Reused the original compiler alias proof after matching actual R1CS, wire-map and dat hashes; no fresh diagnostic compile is claimed.",
               "wrapper_proof_generated": False, "certification": False,
               "finalizer_sha256": sha(Path(__file__).resolve())}
    write_new(attempt / "acceptance.json", receipt)
    write_new(output, receipt)
    require(metadata(output) == receipt, "final receipt failed read-back")
    # Do not print private input hashes or values into the interactive transcript.
    print(json.dumps({"accepted": True, "format": receipt["format"],
                      "receipt": str(output), "source_equations_checked": True,
                      "original_keys_match": True, "wrapper_proof_generated": False}, indent=2))


if __name__ == "__main__":
    main()
