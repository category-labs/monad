"""Collect local public-second correctness and size evidence, not benchmarks."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import shutil

OUT = Path(__file__).resolve().parent
WRAPPER = OUT.parents[1]
HYPERCAT = WRAPPER.parents[2] / "hypercat"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

inputs = [
    (HYPERCAT / "public-second-regression.log", "targeted.log", 3),
    (HYPERCAT / "public-second-outer-regression.log", "outer.log", 18),
    (HYPERCAT / "public-second-whir-regression.log", "whir.log", 61),
    (HYPERCAT / "public-second-default-check.log", "default-check.log", None),
    (WRAPPER / "results/small-wrapper-full/public-second-adapter-check.log", "adapter-check.log", None),
]
records = []
for source, name, count in inputs:
    text = source.read_text(encoding="utf-8-sig")
    assert "error:" not in text and "error[" not in text, source
    if count is None:
        assert "Finished `release` profile" in text, source
    else:
        assert f"test result: ok. {count} passed; 0 failed" in text, source
    shutil.copyfile(source, OUT / name)
    for line in text.splitlines():
        at = line.find('{"kind":')
        if at >= 0:
            record = json.loads(line[at:])
            record["evidence_log"] = name
            records.append(record)
(OUT / "components.json").write_text(json.dumps(records, indent=2) + "\n")

source_files = [HYPERCAT / "hypercat/src" / name for name in [
    "ml_plonk/hyper/zk_snark.rs", "ml_plonk/hyper/mulperm.rs", "pcs/mod.rs",
    "pcs/whir/zk/private_linear.rs", "pcs/whir/zk/codec_shape_tests.rs",
    "ml_plonk/hyper/zk_snark/codec_shape_tests.rs",
]]
source_files += [WRAPPER / "PUBLIC_SECOND_SUMCHECK.md", Path(__file__)]
manifest = {
    "captured_utc": datetime.now(timezone.utc).isoformat(),
    "status": "experimental_opt_in_backend_mode; existing adapter registration unchanged",
    "benchmark_run": False,
    "full_2pow24_cryptographic_proof_generated": False,
    "synthetic_full_shape_is_cryptographic_proof": False,
    "actual_aes_fixture": {
        "rows": 65536, "prefix_and_query_bits": 4, "main_queries": [8,8,8,8],
        "mask_queries_old": 20, "mask_queries_new": 18,
        "ordinary": {"private_pool_old": 369, "private_pool_new": 129,
            "compact_old": 67739, "compact_new": 60315, "canonical_old": 70107, "canonical_new": 62459},
        "direct": {"private_pool_old": 387, "private_pool_new": 147,
            "compact_old": 68507, "compact_new": 62011, "canonical_old": 70875, "canonical_new": 64139},
    },
    "full_synthetic_shape": {"pool_old":659,"pool_new":211,"static_elements_new":276,
        "maximum_submission_old":118760,"maximum_submission_public_q20":111592,
        "maximum_submission_public_q18":108584},
    "commands": [
        "cargo test --release -p hypercat --features experimental-native-zk --lib public_second -- --nocapture --test-threads=1",
        "cargo test --release -p hypercat --features experimental-native-zk --lib ml_plonk::hyper::zk_snark:: -- --nocapture --test-threads=1",
        "cargo test --release -p hypercat --features experimental-native-zk --lib pcs::whir::zk:: -- --nocapture --test-threads=1",
        "cargo check --release -p hypercat",
        "cargo check --release --features small-wrapper-v2 (adapter workspace)",
    ],
    "review": "Read-only privacy implementation audit found no material invariant issue; root separately owns security arguments.",
    "source_sha256": {str(path):digest(path) for path in source_files},
    "evidence_sha256": {path.name:digest(path) for path in OUT.iterdir()
        if path.suffix in {".log", ".json"} and path.name != "manifest.json"},
}
(OUT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"records":len(records),"targeted_passed":3,"outer_passed":18,"whir_passed":61,
    "default_check":"passed","adapter_check":"passed","maximum_submission":108584}))
