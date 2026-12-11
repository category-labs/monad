"""Joint-continuation communication screen for the pinned Goldilocks profile.

This counts the added cap source at an EXISTING WHIR continuation, never a
second full PCS proof. It assumes unchanged query/OOD/security schedules and
does not certify that assumption. Output is a design budget, not proof size.
"""
import hashlib
import json
import math
from pathlib import Path

from canopy_budget import AUDIT, LEDGER, ROOT, SHAPE, frontier, self_check


def distinct(rows, queries):
    return -rows * math.expm1(queries * math.log1p(-1 / rows))


def main():
    self_check()
    selected = json.loads(SHAPE.read_text())
    ledger = json.loads(LEDGER.read_text())
    audit = json.loads(AUDIT.read_text())["proofs"][0]
    shape = selected["projection"]
    schedule = selected["schedule"]
    for key, value in schedule.items():
        if key in ledger["schedule"]:
            assert ledger["schedule"][key] == value, key
    assert shape["queries"]["rounds"] == ledger["schedule"]["round_queries"]
    arity = schedule["fold_arity"]
    assert arity == 16 and schedule["final_log_dimension"] == 8
    initial_variables = 24
    geometry = shape["geometry"]["main"]
    queries = shape["queries"]["rounds"] + [shape["queries"]["final"]]
    initial_leaf_log = geometry[0]["codeword_row_log"]
    initial_q = queries[0]
    original_paths = 32 * frontier(1 << initial_leaf_log, initial_q, initial_leaf_log)
    baseline = shape["bytes"]["expected_compact_submission"]

    # Illustrative dedicated pad commitment using the current mask-code rate
    # and query count. Paired carried/fresh projections share authentication.
    mask_q = shape["queries"]["mask"]
    mask_capacity = 1 << ((1 + mask_q - 1).bit_length())
    mask_length = mask_capacity << schedule["mask_log_blowup"]
    unique_mask_q = distinct(mask_length, mask_q)
    mask_cost = {
        "root": 32,
        "blinded_message_and_randomness": 16 * (1 + mask_q),
        "carried_and_fresh_values": 2 * 16 * unique_mask_q,
        "shared_authentication": 32 * frontier(mask_length, mask_q, mask_length.bit_length()-1),
    }
    mask_total = sum(mask_cost.values())
    rows = []
    for join in range(1, len(geometry)):
        dimension_log = initial_variables - join * arity.bit_length() + join
        row_log = geometry[join]["codeword_row_log"]
        q = queries[join]
        for layout, source_count, padding_log in [("five_columns", 5, 0), ("packed", 1, 3)]:
            height = initial_leaf_log - dimension_log + padding_log
            bottom = 32 * frontier(1 << initial_leaf_log, initial_q, height)
            cap_siblings = 32 * frontier(1 << row_log, q, row_log)
            cap_values = distinct(1 << row_log, q) * arity * 8 * source_count
            auth_delta = bottom + cap_siblings + cap_values - original_paths
            # Only the packed case is the two-source algebra implemented here.
            packed = layout == "packed"
            rows.append(dict(
                join_main_oracle=join, layout=layout,
                aligned_message_log=dimension_log, cap_log_entries=dimension_log-padding_log,
                bottom_height_above_row_hashes=height, cap_source_polynomials=source_count,
                cap_codeword_row_log=row_log, cap_query_count=q,
                removed_original_paths=original_paths, bottom_path_bytes=bottom,
                added_cap_source_values=cap_values, added_cap_source_siblings=cap_siblings,
                authentication_delta=auth_delta,
                remaining_budget_for_all_join_costs=-auth_delta,
                optimistic_total_before_join_costs=baseline+auth_delta,
                masked_pair_cross_bytes=16 if packed else None,
                illustrative_total_with_dedicated_pad_group=(
                    baseline+auth_delta+16+mask_total if packed else None),
                scope=("First join maps to an existing code-switch boundary. Later joins are "
                       "optimistic alignment screens; carrying the pending cap claim there "
                       "still needs a protocol and security analysis."),
            ))

    observed = {entry["name"]: entry for entry in audit["openings"]}
    # The baseline's first three columns share a root and frontier. The codec
    # stores its siblings with source 0 only; confirm before subtracting once.
    assert observed["switch_0/source_1"]["sibling_bytes"] == 0
    assert observed["switch_0/source_2"]["sibling_bytes"] == 0
    assert abs(original_paths - 14507.946833289305) < 1e-6
    print(json.dumps(dict(
        format="monad-canopy-joint-budget-v1",
        scope="Optimistic shared-continuation screen, not a complete proof or security estimate",
        baseline_expected_bytes=baseline, baseline_observed_bytes=audit["submission_bytes"],
        assumptions=["Existing outer codeword dimensions, query counts, and OOD counts remain unchanged",
                     "Cap codewords align with the selected outer code in domain, rows, and folding layout",
                     "All source roots remain separate and bound before challenges",
                     "One outer continuation is retained; no standalone cap PCS is added",
                     "Additional privacy, soundness, transcript and framing costs are not free"],
        dedicated_pad_example={"message_coefficients":1,"randomness_coefficients":mask_q,
                               "codeword_rows":mask_length,"query_count":mask_q,
                               "bytes":mask_cost,"total_bytes":mask_total,
                               "scope":"Illustrative separate mask group; not a lower bound or calibrated new profile"},
        inputs={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in (SHAPE, LEDGER, AUDIT)},
        rows=rows,
    ), indent=2))


if __name__ == "__main__":
    main()
