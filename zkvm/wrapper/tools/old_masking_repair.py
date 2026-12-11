"""Price only the removed private opening-reduction wires.

No new security profile or proof is generated. All commitment, query, reveal,
framing, and source-storage costs remain at the pinned comparison's values.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "results/native-zk-mask-comparison/comparison.json"
MEASUREMENTS = ROOT / "AES_GRINDING_INTEGRATION.md"
OUT = ROOT / "results/old-masking-repair"


def screen():
    old = json.loads(SOURCE.read_text())
    private_group = old["current_mask_components"]["groups"][0]
    rounds = private_group["actual_width"]
    coefficients = private_group["message_coefficients"]
    removed = rounds * (coefficients - 1) * 16
    assert (rounds, coefficients, removed) == (24, 28, 10368)
    assert removed == old["integrated_port_structural_deltas"]["private_reduction_wire_bytes"]
    expected = old["current_submission_expected_bytes"] - removed
    measured = [127184, 127696]
    assert "127,184 / 127,696" in MEASUREMENTS.read_text(encoding="utf-8")
    fallback = old["unique_decoding_repair_screen"]
    return {
        "status": "arithmetic_cost_screen_not_an_emitted_or_security_qualified_proof",
        "candidate": "private common-point entry; group zero is auxiliary data only",
        "removed_wire_bytes": removed,
        "new_commitments": 0,
        "retained": ["all eight mask groups", "all mask reveals and query costs",
                     "all roots, framing and nonces", "8-byte initial source symbols"],
        "baseline_expected_bytes": old["current_submission_expected_bytes"],
        "projected_expected_bytes": expected,
        "projected_expected_kib": expected / 1024,
        "projected_headroom_below_128_kib": 128 * 1024 - expected,
        "historical_measured_bytes": measured,
        "historical_shapes_minus_removed_wires": [
            {"bytes": n - removed, "kib": (n - removed) / 1024} for n in measured],
        "historical_shape_caveat": "New transcript changes Merkle path sharing; these are deltas, not predicted samples.",
        "fallback_mask_queries": fallback["mask_queries"],
        "fallback_subtotal_minus_removed_wires":
            fallback["submission_subtotal_before_other_repairs"] - removed,
        "fallback_caveat": "Conservative separate-mask unique-decoding screen, not a lower bound or complete secure construction.",
        "not_priced": ["soundness retuning", "additional per-prefix tickets",
                       "codec changes", "full privacy composition"],
        "input_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [SOURCE, MEASUREMENTS]},
    }


if __name__ == "__main__":
    result = screen()
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "cost.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
