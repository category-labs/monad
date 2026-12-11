"""Reconcile the shape sweep with accepted wire audits and select experiments."""
import collections
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8-sig"))


def records(name):
    with (ROOT / name).open(encoding="utf-8-sig") as stream:
        return [json.loads(line) for line in stream if line.strip()]


def size(record):
    return record["projection"]["bytes"]["expected_compact_submission"]


def select(rows, **changes):
    schedule = dict(maximum_claims=5, fold_arity=16, final_log_dimension=8,
                    log_blowup=3, mask_log_blowup=11,
                    fresh_main_leaf_group_size=4, fold_grinding_bits=16,
                    query_grinding_bits=20, joint_final_round_commitment=False)
    schedule.update(changes)
    matches = [row for row in rows if row["schedule"] == schedule]
    assert matches, schedule
    assert all(row == matches[0] for row in matches)
    return matches[0]


def main():
    coarse = records("size-sweep.jsonl")
    refined = records("refinement.jsonl")
    rows = [r for r in coarse + refined if r["status"] == "projected"]
    baseline = select(rows, maximum_claims=10)
    five_claims = select(rows)
    assert baseline["projection"]["bytes"] == five_claims["projection"]["bytes"]
    assert baseline["projection"]["queries"] == five_claims["projection"]["queries"]
    ledger = read("../direct-selectors/ledger.json")
    accepted = read("../direct-selectors/summary.json")
    audits = read("../direct-selectors/wire-audit.json")["proofs"]
    compact = [a for a in audits if a["wire_format"] == "HZW2"]
    assert len(compact) == 2
    b = baseline["projection"]["bytes"]
    for audit in compact:
        bits = audit["pcs_categories_bits"]
        fixed = sum(value for key, value in bits.items()
                    if key not in {"opened_values", "merkle_siblings", "framing", "padding"}) / 8
        assert fixed == b["fixed_protocol"] == 34464
        assert bits["framing"] == b["codec_framing_bits"] == 2642
        assert (bits["framing"] + bits["padding"]) / 8 == b["codec_framing_and_padding_bytes"] == 331
        assert audit["outer_prefix_bytes"] + audit["submission_overhead_bytes"] == b["fixed_non_pcs"]
    sec = baseline["projection"]["security"]
    assert math.isclose(sec["projected_complete_interactive_knowledge_bits"],
                        ledger["achieved_soundness_bits"], abs_tol=1e-10, rel_tol=0)
    assert math.isclose(sec["projected_complete_honest_verifier_privacy_bits"],
                        ledger["achieved_honest_verifier_privacy_bits"], abs_tol=1e-10, rel_tol=0)
    assert baseline["projection"]["compute"]["expected_total_nonce_trials"] == 4456448
    chosen = {
        "accepted_baseline": baseline,
        "mild": select(rows, fold_grinding_bits=17, query_grinding_bits=21, mask_log_blowup=12),
        "recommended_latency_experiment": select(rows, fold_grinding_bits=20, query_grinding_bits=21, mask_log_blowup=12),
        "size_target_experiment": select(rows, fold_grinding_bits=21, query_grinding_bits=23, log_blowup=4, mask_log_blowup=12),
        "smallest_refined_expectation": select(rows, fold_grinding_bits=23, query_grinding_bits=24, log_blowup=4, mask_log_blowup=12),
    }
    assert size(chosen["smallest_refined_expectation"]) == min(map(size, rows))
    under = [r for r in rows if size(r) < 128 * 1024]
    trial_ratio = lambda r: r["projection"]["compute"]["total_nonce_trial_ratio_to_baseline"]
    assert trial_ratio(chosen["size_target_experiment"]) == min(map(trial_ratio, under))
    summary = {
        "scope": "Finite-grid expected complete compact submission bytes; no candidate proofs or timings generated.",
        "grids": {name: {"attempted": len(items),
                           "admissible": sum(r["status"] == "projected" for r in items),
                           "rejections": dict(collections.Counter(r["error"] for r in items if r["status"] != "projected"))}
                  for name, items in [("coarse", coarse), ("refined", refined)]},
        "calibration": {"fixed_payload_and_framing_match": True,
                        "security_ledger_matches": True,
                        "capacity_five_and_ten_bytes_equal": True,
                        "baseline_expected_bytes": size(baseline),
                        "accepted_bytes": accepted["compact_submission_bytes"],
                        "actual_minus_expected_bytes": [n - size(baseline) for n in accepted["compact_submission_bytes"]]},
        "candidates": {},
    }
    for name, row in chosen.items():
        p = row["projection"]
        summary["candidates"][name] = {
            "schedule": row["schedule"], "expected_kib": size(row) / 1024,
            "expected_headroom_below_128_kib_bytes": 128 * 1024 - size(row),
            "nonce_trial_ratio": trial_ratio(row),
            "source_codeword_gib": p["geometry"]["initial_source_codeword_total_bytes"] / 2**30,
            "mask_retained_mib": p["geometry"]["mask_retained_state_bytes"] / 2**20,
            "queries": p["queries"],
            "conditional_interactive_soundness_bits": p["security"]["projected_complete_interactive_knowledge_bits"],
        }
    for name, value in [("frontier.json", chosen), ("summary.json", summary)]:
        (ROOT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
