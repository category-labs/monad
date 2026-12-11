"""Validate the accepted Phase 1 witness provenance before invoking the prover."""
import hashlib, json, sys
from pathlib import Path
phase1, profile = map(Path, sys.argv[1:])
raw = phase1 / "monad-l2-proof-poseidon2/raw-witness"
receipt = json.loads((raw / "raw-witness-receipt.json").read_text())
registration = json.loads(profile.read_text())
def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()
checks = {
    "raw_witness": (raw / "raw-witness.bin", receipt["raw_witness_sha256"]),
    "generator_report": (raw / "generator-report.json", receipt["generator_report_sha256"]),
    "verification_receipt": (phase1 / "monad-l2-proof-poseidon2/extracted/report.json", receipt["verification_receipt_sha256"]),
    "leaf_flag_map": (phase1 / "final-compressed-flag-map/leaf-flag-map.json", receipt["leaf_flag_map_sha256"]),
    "r1cs": (phase1 / "final-compressed-export/build/vadcop_final_compressed.r1cs", registration["r1cs_sha256"]),
}
for label, (file, expected) in checks.items():
    assert sha(file) == expected, label
assert receipt["flag_value_matches"] and receipt["flag_raw_wire"] == registration["leaf_flag_raw_wire"]
assert json.loads(checks["verification_receipt"][0].read_text())["cryptographic_verification"]
statement = phase1 / "monad-l2-fixture/expected-statement.bin"
assert statement.is_file()
print(json.dumps({"accepted_phase1_inputs": True, "checked_sha256": {k:v[1] for k,v in checks.items()}, "statement_sha256": sha(statement), "profile_sha256": sha(profile)} ,indent=2))
