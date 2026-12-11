"""Reproducible structural costs; not a complete security calculator.

Reads the actual pinned geometry. Prices a unique-decoding mask alternative
and exposes the separate-mask list factors in the old capacity calculation.
Never labels a protocol or a complete proof security-qualified.
"""
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "results/scalar-fold-accounting/backend-shapes.json"
OUT = ROOT / "results/native-zk-mask-comparison"


def occupied(n, q):
    return -n * math.expm1(q * math.log1p(-1/n)) if n > 1 else 1.0


def frontier(n, q):
    total, subtree = 0.0, 1
    while subtree < n:
        f = subtree/n
        absent = math.exp(q*math.log1p(-f))
        parent_absent = math.exp(q*math.log1p(-2*f)) if 2*f < 1 else 0
        total += (n/subtree)*(absent-parent_absent)
        subtree *= 2
    return total


def mask_cost(groups, q, log_blowup):
    rows, total = [], 0.0
    for i, g in enumerate(groups):
        d = g["message_coefficients"] + q
        capacity = 1 << (d-1).bit_length()
        n = capacity << log_blowup
        # Group zero has a separate fresh root. Other groups precommit the
        # fresh and carried masks under a shared root. All omit fresh values
        # reconstructed from the terminal revealed coefficients.
        trees = 2 if i == 0 else 1
        reveal = g["width"] * d * 16
        values = occupied(n, q) * g["storage_width"] * 16
        siblings = trees * frontier(n, q) * 32
        # Strictly beyond half the minimum distance, so a decoding list has
        # at most one element. The +1/n is an explicit positive margin.
        agreement = (1 + (d-1)/n)/2 + 1/n
        rows.append(dict(group=i, message_coefficients=g["message_coefficients"],
            occupied_coefficients=d, codeword_length=n, capacity=capacity,
            actual_width=g["width"], storage_width=g["storage_width"],
            unique_decoding_agreement=agreement, reveal_bytes=reveal,
            expected_compact_values=values, expected_siblings=siblings))
        total += reveal + values + siblings
    return dict(groups=rows, total_bytes=total,
                scope="mask reveals, compact values and sibling digests only; roots/framing unchanged")


def compare(candidate):
    p, s = candidate["projection"], candidate["schedule"]
    groups, b = p["geometry"]["masks"], p["bytes"]
    old_q = p["queries"]["mask"]
    old = mask_cost(groups, old_q, s["mask_log_blowup"])
    actual = (b["fixed_breakdown"]["mask_reveals"] +
              b["expected_authentication_by_role"]["mask_values"]/2 +
              b["expected_authentication_by_role"]["mask_siblings"])
    if not math.isclose(old["total_bytes"], actual, abs_tol=1e-5):
        raise ValueError("mask cost does not reproduce the executable geometry")

    # This target applies to the UNION of mask spot checks only. It does not
    # certify epsilon, sumcheck, OOD, batching, base gamma, or the compiler.
    spot_target, query_g = 104.0, s["query_grinding_bits"]
    for q in range(old_q, 512):
        unique = mask_cost(groups, q, s["mask_log_blowup"])
        error = sum(r["unique_decoding_agreement"]**q for r in unique["groups"]) * 2**-query_g
        if error <= 2**-spot_target:
            break
    else:
        raise ValueError("unique-decoding mask spot-check search exhausted")

    # Preserve the OLD capacity-list hypothesis, including its domain/packing
    # premise. Use a dyadic padded width so that the packing is well-typed.
    # This product is a conservative usable bound, not a lower bound on lists.
    mask_list_logs = []
    for g in groups:
        n, d = 2**g["codeword_row_log"], g["occupied_coefficients"]
        agreement = 1.05 * 2**-s["mask_log_blowup"]
        width = 1 << (g["width"]-1).bit_length()
        rho = d/n
        bound = max(1.0, width*d/(rho*(agreement-rho)))
        mask_list_logs.append(math.log2(bound))
    epsilon_rows = []
    for stage in p["scalar_fold_audit"]["stages"]:
        d, n, a = stage["occupied_column_degree"], stage["column_length"], stage["arity"]
        main_list = a*n/stage["eta"]
        live_groups = 2*stage["stage"]+2
        mask_bits = sum(mask_list_logs[:live_groups])
        raw_log2 = math.log2(main_list) + mask_bits - p["scalar_fold_audit"]["field_bits"]
        epsilon_rows.append(dict(stage=stage["stage"], live_mask_groups=live_groups,
            log2_main_list_bound=math.log2(main_list), log2_product_mask_list_bound=mask_bits,
            uncapped_log2_error_formula=raw_log2,
            raw_bound_bits=max(0.0,-raw_log2),
            explanation="an upper-bound formula above one is vacuous; no attack follows"))

    source_n = 2**p["geometry"]["main"][0]["codeword_row_log"]
    source_q = p["queries"]["rounds"][0]
    initial_extra = occupied(source_n,source_q)*s["fold_arity"]*sum(p["source_commitment_groups"])*8
    return dict(status="comparison_only_no_certified_profile",
        current_private_handoff_privacy_status="source-level disclosure of terminal witness masks; see PRIVATE_MASK_HANDOFF_LEAK.md",
        scope="pinned capacity profile; full-grid search and protocol implementation not performed",
        current_submission_expected_bytes=b["expected_compact_submission"],
        current_mask_components=old,
        current_mask_component_bytes=actual,
        old_capacity_epsilon_product_screen=epsilon_rows,
        unique_decoding_repair_screen=dict(mask_queries=q,
            mask_query_union_target_bits=spot_target, mask_query_union_bits=-math.log2(error),
            components=unique, mask_component_delta_bytes=unique["total_bytes"]-actual,
            submission_subtotal_before_other_repairs=b["expected_compact_submission"]+unique["total_bytes"]-actual,
            caveat="Only masks are retuned. All other tickets, proof terms, and integration remain unpriced."),
        integrated_port_structural_deltas=dict(
            removable_mask_component_bytes_if_all_masks_migrate=actual,
            extra_initial_source_opening_bytes_if_all_source_symbols_use_extension=initial_extra,
            initial_codeword_bytes_current=p["geometry"]["initial_source_codeword_total_bytes"],
            initial_codeword_bytes_direct_extension_port=2*p["geometry"]["initial_source_codeword_total_bytes"],
            private_outer_field_elements=p["private_mask_elements"],
            private_reduction_wire_bytes=24*(groups[0]["message_coefficients"]-1)*16,
            caveat="Deltas only. A common-point auxiliary relation, fresh-input proof, auxiliary layout, query retuning, and tickets must be designed before a total is meaningful."))


def main():
    source = json.loads(SOURCE.read_text())
    c = next(c for c in source["capacity"] if all(c["schedule"][k] == v for k,v in
        dict(fold_arity=16, log_blowup=3, final_log_dimension=8, mask_log_blowup=12).items()))
    result = compare(c)
    result["source_sha256"] = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT/"comparison.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k != "current_mask_components"},indent=2))


if __name__ == "__main__":
    main()
