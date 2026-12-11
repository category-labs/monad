"""Summarize serial kernel runs and bind them to the measured source overlay."""

import hashlib
import json
from pathlib import Path
import statistics

ROOT = Path(__file__).resolve().parent


def summarize(name):
    records = [json.loads(line) for line in (ROOT / name).read_text().splitlines()]
    setup, *samples = records
    assert samples and all(row["verified"] for row in samples)
    assert len({(row["checksum_c0"], row["checksum_c1"]) for row in samples}) == 1
    fields = [key for key in samples[0] if key.endswith("_s")]
    medians = {key: statistics.median(row[key] for row in samples) for key in fields}
    # Include the scalar candidate's combined table preparation conservatively.
    # SIMD owns a separate preparation timer and requires factor construction.
    inclusive = {
        key: statistics.median(
            row[key] + row["extraction_s"] + row["preparation_s"]
            + (row["simd_preparation_s"] if key == "simd_s" else 0)
            for row in samples
        )
        for key in ("coefficient_s", "evaluations_s", "grouped_s", "simd_s")
    }
    return {
        "setup": setup,
        "sample_count": len(samples),
        "median_seconds": medians,
        "candidate_seconds_including_extraction_preparation": inclusive,
        "speedup_including_extraction_preparation": {
            key: medians["scalar_s"] / value for key, value in inclusive.items()
        },
    }


summary = {
    "date": "2026-12-01",
    "scope": "Synthetic affine index, actual [7,7,6,6] round algebra; no full proof",
    "execution": "Sequential candidates and samples; one pinned CPU; boost disabled",
    "reduced": summarize("reduced.jsonl"),
    "full": summarize("full.jsonl"),
    "source_overlay_sha256": hashlib.sha256((ROOT / "source-overlay.tar.gz").read_bytes()).hexdigest(),
}
(ROOT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
