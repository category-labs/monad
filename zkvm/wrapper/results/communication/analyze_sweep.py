"""Select communication candidates; projections are expectations, not bounds."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = "expected_submission_before_pcs_codec_framing"


def main():
    rows = [json.loads(line) for line in (HERE / "size-sweep.jsonl").read_text().splitlines()]
    valid = [row for row in rows if row["status"] == "projected"]
    baseline_schedule = dict(fold_arity=16, final_log_dimension=12, log_blowup=3,
                             mask_log_blowup=11, fresh_main_leaf_group_size=16,
                             fold_grinding_bits=12, query_grinding_bits=16,
                             joint_final_round_commitment=False)
    baseline, = [row for row in valid if row["schedule"] == baseline_schedule]
    receipt = json.loads((HERE.parent / "first-message-full" / "verify-and-test-0.json").read_text())
    bound = baseline["projection"]["security"]["projected_complete_interactive_knowledge_bits"]
    assert abs(bound - receipt["ledger"]["achieved_soundness_bits"]) < 1e-10
    assert baseline["projection"]["bytes"]["fixed_protocol"] == 94928
    choices = {}
    for budget in [(12, 16), (16, 16), (16, 20), (20, 20)]:
        candidates = [row for row in valid if
                      (row["schedule"]["fold_grinding_bits"],
                       row["schedule"]["query_grinding_bits"]) == budget]
        choices[f"fold{budget[0]}_query{budget[1]}"] = min(
            candidates, key=lambda row: row["projection"]["bytes"][SIZE])
    integration_candidates = {}
    for arity in (8, 16):
        candidates = [row for row in valid if
                      row["schedule"]["fold_arity"] == arity and
                      row["schedule"]["fold_grinding_bits"] == 16 and
                      row["schedule"]["query_grinding_bits"] == 20 and
                      row["schedule"]["log_blowup"] <= 3]
        integration_candidates[f"fold{arity}"] = min(
            candidates, key=lambda row: row["projection"]["hypothetical_source_grouping"][SIZE])
    result = {
        "scope": "Shape-only expected sizes, including 10293 non-PCS bytes but excluding PCS count/flag framing and final byte padding. No new proof, latency, or peak-memory measurement. The search is finite, not an optimality claim.",
        "rows": len(rows), "projected": len(valid), "rejected": len(rows) - len(valid),
        "baseline_shape_bound_matches_acceptance_receipt": True,
        "baseline": baseline, "best_per_grinding_budget": choices,
        "width_five_integration_candidates": integration_candidates,
    }
    (HERE / "frontier.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
