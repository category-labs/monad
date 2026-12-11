#!/usr/bin/env python3
"""Size and masking screen for the proposed final-only ZK protocol.

This does not build a circuit or assign a complete security level. The supplied
report must be the frozen six-stage report; every existing ledger is checked.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path

from plonky2_joint_mask_cost import compact_bound, frontier


Q = (1 << 64) - (1 << 32) + 1


def ledger(*, degree_bits, rate_bits, queries, folds, widths,
           openings, hash_bytes=25, cap_height=0, nonce_bytes=32,
           derived_fixed=False):
    if sum(folds) > degree_bits:
        raise ValueError("FRI folds exceed polynomial degree bits")
    initial_height = degree_bits + rate_bits
    fold_heights = []
    height = initial_height
    for arity_bits in folds:
        height -= arity_bits
        fold_heights.append(height)
    if min([initial_height, *fold_heights]) < cap_height:
        raise ValueError("Merkle cap exceeds a tree")
    cap_bytes = (1 << cap_height) * hash_bytes
    initial_distinct = min(queries, 1 << initial_height)
    fold_distinct = [min(queries, 1 << height) for height in fold_heights]
    sent_widths = widths[1:] if derived_fixed else widths
    sent_openings = openings - widths[0] if derived_fixed else openings
    if sent_openings < 0:
        raise ValueError("fixed columns exceed the opening count")
    parts = {
        "commitment_caps": (len(widths) - 1) * cap_bytes,
        "opening_values": 16 * sent_openings,
        "fri_commitment_caps": len(folds) * cap_bytes,
        "fri_initial_values": 8 * initial_distinct * sum(sent_widths),
        "fri_initial_authentication": len(sent_widths) * hash_bytes * frontier(
            initial_height, cap_height, queries),
        "fri_fold_values": 16 * sum(
            count * ((1 << arity) - 1)
            for count, arity in zip(fold_distinct, folds, strict=True)),
        "fri_fold_authentication": hash_bytes * sum(
            frontier(height, cap_height, queries) for height in fold_heights),
        "framing": (4 * queries + len(sent_widths) * initial_distinct
                    + sum(fold_distinct)),
        "terminal_polynomial": 16 * (1 << (degree_bits - sum(folds))),
        "pow_witness": 8,
        "public_inputs": 544,
    }
    parts["total"] = sum(parts.values())
    return {
        "shape": {"degree_bits": degree_bits, "rate_bits": rate_bits,
                  "queries": queries, "folds": list(folds),
                  "widths": list(widths), "openings": openings,
                  "hash_bytes": hash_bytes, "cap_height": cap_height,
                  "nonce_bytes": nonce_bytes, "derived_fixed": derived_fixed},
        "breakdown": parts,
        "complete_bound_bytes": parts["total"] - 544 + 269 + nonce_bytes,
        # The terminal codec infers indices and frontier lengths from its
        # authenticated registration and transcript, without row markers.
        "native_codec_payload_bound_bytes": parts["total"] - 544 + nonce_bytes - parts["framing"],
        "native_codec_complete_bound_bytes": parts["total"] - 544 + 269 + nonce_bytes - parts["framing"],
        "preinstalled_fixed_coefficients_bytes": widths[0] * (1 << degree_bits) * 8 if derived_fixed else 0,
    }


def masking_bounds(*, degree_bits=12, ordinary_rows=32, pairs=240,
                   queries=7, chunk_sizes=(8, 8, 7, 7, 7)):
    # Logarithms report numerical bounds; the document gives the proof.
    n = 1 << degree_bits
    routed = sum(chunk_sizes)
    m_wire = queries + 2
    m_z = 2 * queries + 4
    exceptional_pairs = 3 * routed
    useful_pairs = pairs - exceptional_pairs - (m_z - 1)
    if useful_pairs <= 0 or ordinary_rows < m_wire:
        raise ValueError("not enough mask rows for the selected bound")
    chunk = (math.log2(pairs * len(chunk_sizes) / 2) + math.log2(Q)
             + min(chunk_sizes) * (math.log2(3) - math.log2(Q) / 2))
    additive = (-1 + len(chunk_sizes) * m_z * math.log2(Q)
                + useful_pairs * (math.log2(10) - math.log2(Q * Q - 1)))
    scalar = (-1 + len(chunk_sizes) * m_z * math.log2(Q) / 2
              + useful_pairs * (math.log2(10) - math.log2(Q - 1)))
    wire = (math.log2(135 / 2) + m_wire * math.log2(Q) / 2
            + (ordinary_rows - m_wire + 1) * (1 - math.log2(Q - 2)))
    abort = math.log2(routed * n) - 2 * math.log2(Q)
    largest = max(chunk, additive, scalar, wire, abort)
    total = largest + math.log2(sum(
        2 ** (bound - largest) for bound in (chunk, additive, scalar, wire, abort)))
    return {
        "ordinary_rows": ordinary_rows, "paired_rows": pairs,
        "total_added_rows": ordinary_rows + 2 * pairs,
        "chunk_sizes": list(chunk_sizes), "wire_conditions": m_wire,
        "coordinate_conditions": m_z, "exceptional_pairs": exceptional_pairs,
        "retained_nonzero_pairs": useful_pairs,
        "log2_error_upper_bounds": {
            "chunk_replacement": chunk, "additive_permutation": additive,
            "additive_scalar_branch": scalar,
            "joint_wires": wire, "denominator_failure": abort, "sum": total},
        "scope": "Independent evaluation law; not total compiled ZK or soundness.",
    }


def calculate(report):
    for stage in report["stages"]:
        assert compact_bound(stage) == stage["compact_upper_bound"]["breakdown"]
    final = next(stage for stage in report["stages"] if stage["stage"] == "final")
    baseline = ledger(degree_bits=12, rate_bits=11, queries=7, folds=(3, 3),
                      widths=(43, 135, 10, 16), openings=206, nonce_bytes=0)
    assert baseline["breakdown"] == final["compact_upper_bound"]["breakdown"]
    assert baseline["complete_bound_bytes"] == report["submission"]["complete_bound_bytes"]
    candidates = {}
    for degree_bits in (12, 13):
        for folds in ((3, 3), (4, 3), (3, 4), (4, 4)):
            key = f"d{degree_bits}-folds{'-'.join(map(str, folds))}"
            candidates[key] = ledger(
                degree_bits=degree_bits, rate_bits=11, queries=7, folds=folds,
                widths=(43, 139, 14, 24), openings=208)
    capacity_geometry = {}
    for degree_bits, folds in ((12, (3, 3)), (13, (4, 3))):
        for queries in (8, 9):
            capacity_geometry[f"d{degree_bits}-q{queries}"] = ledger(
                degree_bits=degree_bits, rate_bits=11, queries=queries,
                folds=folds, widths=(43, 139, 14, 24), openings=208,
                derived_fixed=True)
    return {
        "status": "separate terminal backend passes local small-proof tests; full application geometry remains projected",
        "frozen_complete_bound_bytes": baseline["complete_bound_bytes"],
        "frozen_measured_packet_bytes": report["submission"]["submission_bytes"],
        "candidates": candidates,
        "capacity_candidate_geometry": capacity_geometry,
        "capacity_candidate_scope": (
            "Independent generators and derived fixed columns are not yet implemented. "
            "No finite capacity or chain-security bound is certified. "
            "Fixed coefficients must be available to the verifier without per-proof delivery."),
        "masking": {str(d): masking_bounds(degree_bits=d) for d in (12, 13)},
        "recorded_final_gates_before_build": final["gates_before_build"],
        "rows_available_for_build_additions_after_512_masks_at_4096": (
            4096 - final["gates_before_build"] - 512),
        "soundness_query_work_screens_only": {
            "capacity_heuristic": 7 * 11 + 24,
            "limiting_johnson_not_an_attained_bound": 7 * 11 / 2 + 24,
            "johnson_a_004_nonce_trial_exponent": -7 * math.log2(0.04) + 24,
            "warning": "No field, list, hash, Fiat-Shamir, or recursion losses included.",
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    raw = args.report.read_bytes()
    result = calculate(json.loads(raw))
    result["report_sha256"] = hashlib.sha256(raw).hexdigest()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8", newline="\n")
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
