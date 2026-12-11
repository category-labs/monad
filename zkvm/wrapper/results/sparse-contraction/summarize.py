"""Derive per-proof costs from the serial actual-index experiment."""

import json
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent
records = [json.loads(line) for line in (ROOT / "actual.jsonl").read_text().splitlines()]
by_sample = {}
for row in records:
    if "sample" in row:
        by_sample.setdefault(row["sample"], {})[row["stage"]] = row
assert len(by_sample) == 3
totals = []
for sample, stages in sorted(by_sample.items()):
    checked = stages["checked"]
    assert checked["verified"] and checked["checked_scalar"] == (sample == 0)
    eq = stages["equality"]["seconds"]
    full = stages["full_simd"]
    sparse = stages["sparse_simd"]
    shared = eq + full["factor_s"]
    totals.append({
        "sample": sample,
        "equality_s": eq,
        "full_simd_kernel_s": full["seconds"],
        "sparse_simd_kernel_s": sparse["seconds"],
        "contraction_kernel_s": checked["contraction_s"],
        "full_simd_online_s": shared + full["prepare_s"] + full["seconds"],
        "sparse_simd_online_s": shared + full["prepare_s"] + sparse["identity_s"]
        + sparse["delta_weights_s"] + sparse["seconds"],
        "contraction_online_s": shared + sparse["identity_s"] + checked["contraction_s"],
    })
medians = {key: median(row[key] for row in totals) for key in totals[0] if key != "sample"}
summary = {
    "date": "2026-12-01",
    "scope": "Accepted wrapper permutation, three deterministic synthetic challenge sets; isolated second group round",
    "scalar_sample_0_seconds": by_sample[0]["scalar"]["seconds"],
    "samples": totals,
    "medians": medians,
    "full_simd_to_sparse_simd_online_speedup": medians["full_simd_online_s"] / medians["sparse_simd_online_s"],
    "full_simd_to_contraction_online_speedup": medians["full_simd_online_s"] / medians["contraction_online_s"],
    "preprocessing": [row for row in records if "sample" not in row],
    "mapping_receipt": json.loads((ROOT / "mapping-receipt.json").read_text()),
}
(ROOT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
