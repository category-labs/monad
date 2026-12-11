"""Collect synthetic Johnson parameter/codec evidence, without security qualification."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import shutil

OUT = Path(__file__).resolve().parent
WRAPPER = OUT.parents[1]
HYPERCAT = WRAPPER.parents[2] / "hypercat"
SOURCE = HYPERCAT / "johnson-codec-regression.log"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

text = SOURCE.read_text(encoding="utf-8-sig")
assert "test result: ok. 3 passed; 0 failed" in text
assert "error:" not in text and "error[" not in text
shutil.copyfile(SOURCE, OUT / "codec.log")
records = []
for line in text.splitlines():
    at = line.find('{"kind":')
    if at >= 0:
        records.append(json.loads(line[at:]))
summaries = {r["fixture"]:r for r in records if r["kind"] == "johnson_synthetic_serialization_not_a_proof"}
assert summaries["johnson-rational-fallback"]["complete_submission"] == 165240
assert summaries["johnson-comparable-margin"]["complete_submission"] == 164360
assert summaries["johnson-target102"]["complete_submission"] == 155816
(OUT / "components.json").write_text(json.dumps(records, indent=2) + "\n")
paths = [
    HYPERCAT / "hypercat/src/pcs/whir/zk/codec.rs",
    HYPERCAT / "hypercat/src/pcs/whir/zk/codec_johnson_tests.rs",
    HYPERCAT / "hypercat/src/pcs/whir/zk/codec_shape_tests.rs",
    HYPERCAT / "hypercat/src/pcs/whir/zk.rs",
    HYPERCAT / "hypercat/src/pcs/whir/zk/soundness.rs",
    WRAPPER / "results/small-wrapper-johnson/johnson.json",
    OUT / "README.md", Path(__file__),
]
manifest = {
    "captured_utc":datetime.now(timezone.utc).isoformat(),
    "status":"synthetic_parameter_and_codec_conformance_only",
    "tests_passed":3,"cryptographic_proof_generated":False,"benchmark_run":False,
    "production_protocol_changed":False,"security_status":"ExplicitlyUncalibrated",
    "command":"cargo test --release -p hypercat --features experimental-native-zk --lib public_second_johnson -- --nocapture --test-threads=1",
    "summaries":summaries,
    "source_sha256":{str(p):sha(p) for p in paths},
    "evidence_sha256":{p.name:sha(p) for p in [OUT / "codec.log",OUT / "components.json"]},
}
(OUT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"records":len(records),"tests_passed":3,"maximum_comparable_submission":164360}))
