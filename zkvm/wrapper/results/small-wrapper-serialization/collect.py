"""Archive local codec-shape and actual-proof byte-accounting evidence."""
from pathlib import Path
import hashlib
import json
import shutil
from datetime import datetime, timezone

OUT = Path(__file__).resolve().parent
WRAPPER = OUT.parents[1]
HYPERCAT = WRAPPER.parents[2] / "hypercat"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

logs = [
    (HYPERCAT / "synthetic-serialization-regression.log", "synthetic-codec.log"),
    (HYPERCAT / "aes-component-regression.log", "actual-aes-components.log"),
    (WRAPPER / "results/small-wrapper-full/synthetic-envelope-regression.log", "synthetic-envelope.log"),
]
records = []
for source, name in logs:
    text = source.read_text(encoding="utf-8-sig")
    assert "test result: ok." in text and "0 failed" in text, source
    shutil.copyfile(source, OUT / name)
    for line in text.splitlines():
        offset = line.find('{"kind":')
        if offset >= 0:
            records.append(json.loads(line[offset:]))

summary = next(r for r in records if r["kind"] == "synthetic_serialization_not_a_proof")
assert summary["complete_submission"] == 118760
pcs = {r["fixture"]: r for r in records if r["kind"] == "pcs_ledger"}
assert pcs["synthetic-full"]["compact"] == 108291
assert pcs["aes-65536-direct"]["compact"] == 62499
assert pcs["aes-65536-ordinary"]["compact"] == 62019
(OUT / "components.json").write_text(json.dumps(records, indent=2) + "\n")

paths = [
    HYPERCAT / "hypercat/src/pcs/whir/zk/codec_shape_tests.rs",
    HYPERCAT / "hypercat/src/ml_plonk/hyper/mulperm/codec_shape_tests.rs",
    HYPERCAT / "hypercat/src/ml_plonk/hyper/zk_snark/codec_shape_tests.rs",
    WRAPPER / "adapter/src/submission.rs",
    WRAPPER / "SMALL_WRAPPER_SERIALIZATION.md",
    WRAPPER / "results/small-wrapper-masks/wire-bound.json",
    Path(__file__),
]
manifest = {
    "captured_utc": datetime.now(timezone.utc).isoformat(),
    "scope": "Test-only serialization accounting plus actual AES 65536-row proof regression",
    "synthetic_is_cryptographic_proof": False,
    "full_2pow24_proof_generated": False,
    "production_codec_changed": False,
    "source_note": "Hashes capture the isolated test helpers and evidence. Concurrent production work means this is not a frozen full-workspace snapshot.",
    "commands": [
        "cargo test --release -p hypercat --features experimental-native-zk --lib synthetic_registered -- --nocapture",
        "cargo test --release -p hypercat --features experimental-native-zk --lib indexed_aes_sixteen_arity_four_stages_round_trip -- --nocapture --test-threads=1",
        "cargo test --release --features small-wrapper-v2 --lib synthetic_maximum_wrapper_payload_has_exact_submission_framing -- --nocapture",
    ],
    "results": {"synthetic_codec_tests_passed": 2, "actual_aes_test_passed": 1,
        "actual_aes_selector_variants": 2, "synthetic_envelope_tests_passed": 1},
    "source_sha256": {str(p): sha(p) for p in paths},
    "evidence_sha256": {p.name: sha(p) for p in OUT.iterdir()
        if p.suffix in {".log", ".json"} and p.name != "manifest.json"},
}
(OUT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"records": len(records), "maximum_complete_submission": 118760,
    "actual_aes_compact_proofs": [67739, 68507]}))
