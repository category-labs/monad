"""Compare shared-mask Canopy against matched Johnson outer profiles."""
import hashlib
import json
import sys
from pathlib import Path

from canopy_budget import self_check
from canopy_shared_mask import cost

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "results/canopy-johnson"


def pinned(schedule):
    return all(schedule[k] == v for k, v in dict(fold_arity=16,
        final_log_dimension=8, log_blowup=3, mask_log_blowup=12).items())


def compact(row):
    if row is None:
        return None
    return {k: row[k] for k in ["schedule", "digest_slots", "main_queries", "mask_queries",
        "outer_expected_bytes", "joined_expected_bytes", "saved_bytes", "shared_mask",
        "sensitivity_one_more_joint_query_minimum_bytes", "conditional_security_screen"]}


def main():
    self_check()
    # Generalizing the agreement selector must preserve the prior capacity
    # results, including their complete-size and framing arithmetic.
    prior_dir = ROOT / "results/canopy-shared-mask"
    prior_shapes = json.loads((prior_dir / "backend-shapes.json").read_text())
    prior_rows = json.loads((prior_dir / "accounting.json").read_text())["rows"]
    key = lambda row: (json.dumps(row["schedule"], sort_keys=True), row["digest_slots"])
    prior_by_key = {key(row): row for row in prior_rows}
    checked = 0
    for shape in prior_shapes:
        for slots in [8, 4]:
            row = cost(shape, slots)
            if row is not None:
                old = prior_by_key[key(row)]
                assert abs(row["joined_expected_bytes"] - old["joined_expected_bytes"]) < 1e-8
                assert abs(row["saved_bytes"] - old["saved_bytes"]) < 1e-8
                checked += 1
    path = OUT / "backend-shapes.json"
    source = json.loads(path.read_text())
    shapes = source["admitted"]
    rows, skipped = [], []
    for shape in shapes:
        for slots in [8, 4]:
            row = cost(shape, slots, johnson=True)
            if row is None:
                skipped.append(dict(schedule=shape["schedule"], digest_slots=slots,
                    reason="appended mask coefficient changes power-of-two capacity"))
            else:
                rows.append(row)
    rows.sort(key=lambda row: row["joined_expected_bytes"])
    pinned_rows = [row for row in rows if pinned(row["schedule"])]
    best_outer = min(shapes, key=lambda x:x["projection"]["bytes"]["expected_compact_submission"], default=None)
    best_four = next((row for row in rows if row["digest_slots"] == 4), None)
    result = dict(format="canopy-johnson-comparison-v1", model=source["model"],
        scope="Expected complete-submission cost; no integrated proof or composed security certificate",
        target_bits=100, grinding=source["grinding"], source_log_blowup_maximum=3,
        backend_source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        admitted_outer_profiles=len(shapes), rejected_backend_records=len(source["rejected"]),
        unchanged_capacity_cost_rows=checked,
        skipped_mask_capacity=skipped, pinned=pinned_rows,
        best_outer=(dict(schedule=best_outer["schedule"],
            expected_bytes=best_outer["projection"]["bytes"]["expected_compact_submission"],
            security=best_outer["projection"]["security"]) if best_outer else None),
        best_four_element=best_four, rows=rows)
    (OUT / "accounting.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(dict(admitted=len(shapes), rejected=len(source["rejected"]),
        skipped_mask_capacity=len(skipped), pinned=[compact(row) for row in pinned_rows],
        best_outer=result["best_outer"], best_four_element=compact(best_four)), indent=2))


if __name__ == "__main__":
    main()
