#!/usr/bin/env python3
"""Recompute mask cost scenarios from the frozen recursive-proof report."""

import argparse
import hashlib
import json
from pathlib import Path


def frontier(height, cap, queries):
    """Maximum Merkle authentication boundary in digests."""
    if height == cap:
        return 0
    distinct = min(queries, 1 << (height - 1))
    return (
        2 * min(distinct, 1 << cap)
        + sum(min(distinct, 1 << depth) for depth in range(cap + 1, height))
        - distinct
    )


def compact_bound(stage, *, degree_increase=0, widths=None,
                  extra_openings=0, extra_final_coefficients=0):
    shape = stage["compact_upper_bound"]
    if widths is None:
        widths = shape["initial_leaf_field_elements"]
    queries = shape["query_rounds"]
    digest = shape["hash_bytes"]
    cap_height = shape["cap_height"]
    cap_bytes = (1 << cap_height) * digest
    initial_height = shape["initial_tree_height"] + degree_increase
    fold_heights = [
        height + degree_increase for height in shape["fold_tree_heights"]
    ]
    initial_distinct = min(queries, 1 << initial_height)
    fold_distinct = [min(queries, 1 << height) for height in fold_heights]
    frozen = shape["breakdown"]
    breakdown = {
        "commitment_caps": (len(widths) - 1) * cap_bytes,
        "opening_values": frozen["opening_values"] + 16 * extra_openings,
        "fri_commitment_caps": len(fold_heights) * cap_bytes,
        "fri_initial_values": 8 * initial_distinct * sum(widths),
        "fri_initial_authentication": (
            len(widths) * digest * frontier(initial_height, cap_height, queries)
        ),
        "fri_fold_values": 16 * sum(
            count * width for count, width in
            zip(fold_distinct, shape["fold_leaf_extension_elements"], strict=True)
        ),
        "fri_fold_authentication": digest * sum(
            frontier(height, cap_height, queries) for height in fold_heights
        ),
        "framing": 4 * queries + len(widths) * initial_distinct + sum(fold_distinct),
        "terminal_polynomial": (
            (frozen["terminal_polynomial"] << degree_increase)
            + 16 * extra_final_coefficients
        ),
        "pow_witness": 8,
        "public_inputs": 8 * shape["public_input_count"],
    }
    breakdown["total"] = sum(breakdown.values())
    return breakdown


def calculate(report):
    stages = {stage["stage"]: stage for stage in report["stages"]}
    for name, stage in stages.items():
        if compact_bound(stage) != stage["compact_upper_bound"]["breakdown"]:
            raise ValueError(f"calculated bound differs from frozen ledger for {name}")

    leaf = stages["leaf"]
    frozen = compact_bound(leaf)
    leaf_shape = leaf["compact_upper_bound"]
    widths = leaf_shape["initial_leaf_field_elements"]
    joined_widths = [*widths[:-1], widths[-1] + 4]
    cases = {
        "nine_chunks_and_joined_fri_mask": compact_bound(
            leaf, widths=joined_widths, extra_openings=2
        ),
        "separate_fri_mask_oracle_only": compact_bound(leaf, widths=[*widths, 2]),
        "eight_chunks_with_ninth_terminal_coefficient": compact_bound(
            leaf, widths=[*widths[:-1], widths[-1] + 2], extra_final_coefficients=1
        ),
        "nine_chunks_and_joined_fri_mask_at_degree_bits_20": compact_bound(
            leaf, degree_increase=1, widths=joined_widths, extra_openings=2
        ),
    }
    compiled = report["compiler"]["leaf_row_prediction"]
    final = stages["final"]
    envelope = report["submission"]
    adjustment = (
        envelope["header_bytes"] + envelope["statement_bytes"]
        - envelope["omitted_public_bytes"]
    )
    final_bound = compact_bound(final)["total"] + adjustment
    if final_bound != envelope["complete_bound_bytes"]:
        raise ValueError("calculated terminal bound differs from the frozen ledger")
    query_value_bytes = leaf_shape["query_rounds"] * 4 * 8
    opening_bytes = 2 * 16
    raw = leaf["raw_bytes"]
    return {
        "status": "proposed protocol, unimplemented",
        "frozen_leaf_compact_bytes": leaf["compact_bytes"],
        "frozen_leaf_compact_bound_bytes": frozen["total"],
        "frozen_leaf_padding_rows": (
            compiled["padded_rows"] - compiled["rows_before_blinding"]
            - compiled["zero_knowledge_blinding_rows"]
        ),
        "leaf_compact_bound_cases": {
            name: {
                "breakdown": bound,
                "delta_bytes": bound["total"] - frozen["total"],
            }
            for name, bound in cases.items()
        },
        "leaf_raw_nine_chunks_and_joined_fri_mask": {
            "frozen_bytes": raw,
            "delta_query_values": query_value_bytes,
            "delta_opening_values": opening_bytes,
            "total_bytes": raw + query_value_bytes + opening_bytes,
        },
        "conditional_terminal_bounds_in_bytes": {
            str(final["rows"] << increase):
                compact_bound(final, degree_increase=increase)["total"] + adjustment
            for increase in (0, 1)
        },
        "frozen_submission_bytes": envelope["submission_bytes"],
        "scope": (
            "Size projections conditioned on the specified shape. The terminal "
            "projections hold all dimensions except degree and dependent tree "
            "heights and terminal coefficient count fixed."
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="frozen recursive-proof report.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report_bytes = args.report.read_bytes()
    projection = calculate(json.loads(report_bytes))
    projection["report_sha256"] = hashlib.sha256(report_bytes).hexdigest()
    result = json.dumps(projection, indent=2, sort_keys=True) + "\n"
    if args.output is None:
        print(result, end="")
    else:
        args.output.write_text(result, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
