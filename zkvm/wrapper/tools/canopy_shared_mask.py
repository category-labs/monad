"""Shared-pad privacy checks and matched-schedule Canopy communication model.

This is not a complete Canopy security certificate or an emitted wrapper proof.
The finite-field checks include negative controls for excess leakage and pad reuse.
"""
from collections import Counter
from itertools import product
import hashlib
import json
import math
from pathlib import Path

from canopy_budget import frontier, self_check

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/canopy-shared-mask"
P = 2**64 - 2**32 + 1


def rank(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    pivot = 0
    for col in range(len(a[0]) if a else 0):
        row = next((r for r in range(pivot, len(a)) if a[r][col]), None)
        if row is None:
            continue
        a[pivot], a[row] = a[row], a[pivot]
        scale = pow(a[pivot][col], -1, p)
        a[pivot] = [x * scale % p for x in a[pivot]]
        for r in range(len(a)):
            if r != pivot:
                scale = a[r][col]
                a[r] = [(x - scale*y) % p for x, y in zip(a[r], a[pivot])]
        pivot += 1
        if pivot == len(a):
            break
    return pivot


def view_distribution(secret, gamma, points, expose_pad=False):
    # Toy instance over F_3. Old mask coefficient s=1; appended independent r.
    # Main witness w=secret, public target c=w+r. Fresh main pad tx and fresh
    # mask coefficients t0,tr. Encoding randomizers a,b. Neither fresh mask is
    # used before the terminal claim. P(X)=s+rX+aX^2, T(X)=t0+trX+bX^2.
    p = 3
    result = Counter()
    for r, tx, t0, tr, a, b in product(range(p), repeat=6):
        c = (secret + r) % p
        zmain = (tx + gamma*secret) % p
        z0, zr, za = (t0+gamma) % p, (tr+gamma*r) % p, (b+gamma*a) % p
        fresh_claim = (tx + tr) % p
        assert (zmain + zr - fresh_claim - gamma*c) % p == 0
        opened = []
        for x in points:
            carried = (1 + r*x + a*x*x) % p
            fresh = (t0 + tr*x + b*x*x) % p
            assert (fresh + gamma*carried - z0 - zr*x - za*x*x) % p == 0
            opened.extend((carried, fresh))
        view = (c, zmain, z0, zr, za, fresh_claim, *opened)
        if expose_pad:
            view += (r,)
        result[view] += 1
    return result


def privacy_checks():
    cases = 0
    for gamma in range(3):
        for points in [(1,), (2,), (1, 1)]:
            baseline = view_distribution(0, gamma, points)
            for secret in [1, 2]:
                assert view_distribution(secret, gamma, points) == baseline
            cases += 1
        assert view_distribution(0, gamma, (1, 2)) != view_distribution(1, gamma, (1, 2))
        assert view_distribution(0, gamma, (1,), True) != view_distribution(1, gamma, (1,), True)
    rank_cases = 0
    for m in [1, 4, 28, 29]:
        for q in range(1, 8):
            for count in range(1, q+1):
                xs = [2 + 3*i for i in range(count)]
                matrix = [[pow(x, m+1+j, P) for j in range(q)] for x in xs]
                assert rank(matrix, P) == count
                # Changing the appended coefficient can be absorbed into the
                # encoding randomizers without changing any opened row.
                assert rank([row+[pow(x, m, P)] for row, x in zip(matrix, xs)], P) == count
                rank_cases += 1
    # One extra independent query exhausts the encoding mask for the new pad.
    xs = list(range(1, 9))
    encoding = [[pow(x, 29+j, P) for j in range(7)] for x in xs]
    assert rank(encoding, P) == 7
    assert rank([row+[pow(x, 28, P)] for row, x in zip(encoding, xs)], P) == 8
    return dict(exhaustive_F3_cases=cases, random_tapes_per_secret=3**6,
                goldilocks_rank_cases=rank_cases, negative_controls=[
                    "one excess distinct mask query reveals witness information",
                    "disclosing/reusing the cross pad reveals witness information"],
                scope="Algebraic view only; no claim of a compiled commitment simulator")


def distinct(rows, queries):
    return -rows * math.expm1(queries * math.log1p(-1/rows))


def combine_bits(*bits):
    low = min(bits)
    return low - math.log2(sum(2**(low-b) for b in bits))


def cost(candidate, digest_slots, johnson=False):
    s, p = candidate["schedule"], candidate["projection"]
    masks = p["geometry"]["masks"]
    # General-batch schedule: reduction, initial-fold, first switch, ...
    group = masks[2]
    assert group["width"] == group["storage_width"] == 1
    m, qmask = group["message_coefficients"], group["randomness_coefficients"]
    old_capacity = group["capacity"]
    new_capacity = 1 << (m + 1 + qmask - 1).bit_length()
    if new_capacity != old_capacity:
        return None
    main = p["geometry"]["main"]
    arity = s["fold_arity"]
    nlog = 24 - (arity.bit_length()-1)
    initial_log = main[0]["codeword_row_log"]
    next_log = main[1]["codeword_row_log"]
    qs = p["queries"]["rounds"] + [p["queries"]["final"]]
    q0, q1 = qs[:2]
    height = initial_log - nlog + (digest_slots.bit_length()-1)
    original = 32 * frontier(1 << initial_log, q0, initial_log)
    bottom = 32 * frontier(1 << initial_log, q0, height)
    cap_paths = 32 * frontier(1 << next_log, q1, next_log)
    cap_values = 8 * arity * distinct(1 << next_log, q1)
    # One typed source opening adds a tag and two u32 counts (65 bits).
    # Cross scalar and extra blinded coefficient add 2*128 bits. Root count,
    # group count and vector-count field widths do not change. The new profile
    # fixes the cap cut, limb mapping and pad position; none are resent.
    prior_framing_bits = p["bytes"]["codec_framing_bits"]
    added_bits = 65 + 2*128
    join_fixed = ((prior_framing_bits + added_bits + 7)//8
                  - (prior_framing_bits + 7)//8)
    delta = bottom + cap_paths + cap_values - original + join_fixed
    baseline = p["bytes"]["expected_compact_submission"]
    # Illustrative extra cap-source event under the selected backend agreement
    # convention, not a proof that one event suffices for the composed protocol.
    occupied_rows = (1 << nlog)//arity + q1
    occupied_rate = occupied_rows / (1 << next_log)
    agreement = 1.05 * (math.sqrt(occupied_rate) if johnson else occupied_rate)
    cap_query_bits = -q1 * math.log2(agreement) + s["query_grinding_bits"]
    field_bits = 2*math.log2(P)
    cap_coordinate_count_bound = q0 * (4 if digest_slots == 4 else 5)
    algebra_bits = field_bits - math.log2(2 + cap_coordinate_count_bound - 1)
    outer_bits = p["security"]["projected_complete_interactive_knowledge_bits"]
    # One extra SHARED source query must open both the existing Ext source and
    # the Base cap. It is invalid to price only the cap's additional row.
    extra_paths = 32*(frontier(1 << next_log, q1+1, next_log)
                       - frontier(1 << next_log, q1, next_log))
    extra_values = arity*24*(distinct(1 << next_log, q1+1)-distinct(1 << next_log, q1))
    return dict(schedule=s, agreement_model="johnson" if johnson else "conditional_full_rate",
                digest_slots=digest_slots, height=height, main_queries=qs, mask_queries=qmask,
                outer_expected_bytes=baseline, joined_expected_bytes=baseline+delta,
                saved_bytes=-delta, removed_paths=original, bottom_paths=bottom,
                added_cap_paths=cap_paths, added_cap_values=cap_values,
                cross_message_bytes=16, added_blinded_coefficient_bytes=16,
                extra_source_framing_bits=65, fixed_and_framing_delta_bytes=join_fixed,
                shared_mask=dict(message_before=m, message_after=m+1,
                    randomness=qmask, occupied_before=m+qmask, occupied_after=m+qmask+1,
                    capacity=old_capacity, codeword_rows=1 << group["codeword_row_log"],
                    root_delta=0, value_delta=0, frontier_delta=0),
                sensitivity_one_more_joint_query_minimum_bytes=2*extra_paths+extra_values,
                sensitivity_using_Ext_cap_values_extra_bytes=cap_values,
                conditional_security_screen=dict(outer_bits=outer_bits,
                    added_cap_query_event_bits=cap_query_bits, fixed_witness_algebra_bits=algebra_bits,
                    one_cap_event_union_bits=combine_bits(outer_bits,cap_query_bits,algebra_bits),
                    two_cap_events_union_bits=combine_bits(outer_bits,cap_query_bits,cap_query_bits,algebra_bits),
                    scope="Arithmetic headroom only. Not a composed list-decoding or Fiat-Shamir theorem."))


def main():
    self_check()
    checks = privacy_checks()
    shapes_path = OUT / "backend-shapes.json"
    shapes = json.loads(shapes_path.read_text())
    rows = [row for candidate in shapes for slots in [8,4]
            if (row := cost(candidate, slots)) is not None]
    rows.sort(key=lambda row: row["joined_expected_bytes"])
    pinned = [row for row in rows if all(row["schedule"][k] == v for k,v in
        dict(fold_arity=16, final_log_dimension=8, log_blowup=3, mask_log_blowup=12).items())]
    assert len(pinned) == 2
    for row in pinned:
        assert row["shared_mask"]["message_before"] == 28
        assert row["shared_mask"]["randomness"] == 7
        assert row["shared_mask"]["capacity"] == 64
        assert row["fixed_and_framing_delta_bytes"] == 40
    delta = (2**64-P)/2**64
    result = dict(format="canopy-shared-mask-study-v1", privacy_checks=checks,
        scope="Local shared-mask proof and conditional complete-submission cost model; no integrated wrapper proof",
        shape_source_sha256=hashlib.sha256(shapes_path.read_bytes()).hexdigest(),
        native_digest=dict(bytes=32, goldilocks_elements=4,
            output_entropy_bits=4*math.log2(P), birthday_exponent_bits=2*math.log2(P),
            rejection_probability_per_word=delta, expected_extra_XOF_words=4*delta/(1-delta),
            hash_assumption="Domain-separated BLAKE3 XOF modeled as an ideal random stream; exact rejection sampling"),
        pinned=pinned, profiles_admitted=len(shapes), rows=rows,
        unresolved=["Cap coordinate reduction and mixed-source WHIR composition",
            "Complete decoding-list/Fiat-Shamir accounting for the additional source",
            "Compiled privacy of cap commitments and all inherited source openings",
            "Production codec and proof/verifier integration; emitted byte calibration"])
    (OUT / "accounting.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(dict(checks=checks, pinned=[{k:r[k] for k in
        ["digest_slots","saved_bytes","joined_expected_bytes","fixed_and_framing_delta_bytes",
         "sensitivity_one_more_joint_query_minimum_bytes","conditional_security_screen"]} for r in pinned],
        best={k:rows[0][k] for k in ["schedule","saved_bytes","joined_expected_bytes"]}), indent=2))


if __name__ == "__main__":
    main()
