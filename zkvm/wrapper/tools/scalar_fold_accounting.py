"""Offline scalar-fold ledger and ticket pricing on actual exported columns.

The byte figures are partial projections, not security-qualified profiles.
Native-ZK Lemma 6.5 adds mask-list factors and an earlier epsilon event that
this coordinate-only experiment does not repair. Every output fails the
full-security certification gate. This does not change the executable.
"""
import hashlib
import copy
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/scalar-fold-accounting"
TARGET = 100.25


def bits(p):
    return -math.log2(p) if p else None


def affine_error(model, d, n, agreement, q):
    rho = d / n
    if model == "johnson":
        r = (d - 1) / n
        slack = agreement - math.sqrt(r)
        if slack <= 0 or agreement <= math.sqrt(rho):
            raise ValueError("actual occupied code exceeds selected Johnson agreement")
        m = max(3, math.ceil(math.sqrt(r) / slack))
        t = m + 0.5
        return ((2*t**5 + 3*t*(1-agreement)*r)*n/(3*r**1.5) + t/math.sqrt(r))/q
    eta = agreement - rho
    if eta <= 0:
        raise ValueError("actual occupied code exceeds selected capacity agreement")
    if eta < 2 / n:
        raise ValueError("capacity slack is below the inherited minimum 2*rho/degree")
    return d / (eta * rho**2 * q)


def list_bound(model, column_degree, n, parent_width, agreement):
    rho = column_degree / n
    if model == "johnson":
        # Alphabet-independent Johnson bound for the interleaved code. The
        # looser numerator one avoids exploiting a fractional list rounding.
        return max(1.0, 1 / (agreement**2-rho))
    # The packed parent embeds into a scalar RS code of length parent_width*n
    # and degree parent_width*column_degree. Common-row agreement implies
    # scalar agreement, so the stated capacity list conjecture applies here.
    return max(1.0, parent_width * column_degree / (rho * (agreement-rho)))


def terms(model, stage, q):
    a = stage["arity"]
    assert a >= 2 and a & (a-1) == 0
    d, n, agreement = (stage[k] for k in ("occupied_column_degree", "column_length", "agreement"))
    beta = affine_error(model, d, n, agreement, q)
    rows = []
    for coordinate in range(1, a.bit_length()):
        parent = a >> (coordinate-1)
        child = parent // 2
        size = list_bound(model, d, n, parent, agreement)
        mca = child * beta
        sumcheck = stage["wire_degree"] * size / q
        rows.append(dict(stage=stage["stage"], coordinate=coordinate,
            parent_width=parent, child_width=child, candidate_list_bound=size,
            mca_error=mca, list_sumcheck_error=sumcheck,
            raw_error=mca+sumcheck, raw_bits=bits(mca+sumcheck)))
    return rows


def native_zk_gate(model, stages, q):
    """Expose the omitted pre-ticket event; never certify a partial screen.

    These epsilon figures substitute L_mask=1. They are optimistic formula
    evaluations, NOT bounds for the implemented separate-mask construction.
    A loose formula failing the target is not an attack or a security ceiling.
    """
    epsilon = []
    for stage in stages:
        size = list_bound(model, stage["occupied_column_degree"],
                          stage["column_length"], stage["arity"], stage["agreement"])
        epsilon.append(dict(stage=stage["stage"], main_list_bound=size,
                            assumed_mask_list_bound=1,
                            optimistic_accounted_bits=bits(size/q),
                            current_epsilon_grinding_bits=0))
    return dict(certified=False,
        source="ePrint 2026/391, February 25 version, Lemma 6.5 and Theorem 9.10",
        epsilon_terms_mask_list_one=epsilon,
        unresolved=[
            "epsilon error L_main*L_masks/Q occurs before the first ticket",
            "coordinate sumcheck error requires ell_zk*L_main*L_masks/Q",
            "heterogeneous carried mask groups require a joint-list bound",
            "OOD and code-switch zero-evader errors also require list factors",
            "full hiding and Fiat-Shamir/AES composition remain to be justified"],
        newer_version="November 16 revision changes the construction; its integrated masks are not implemented")


def evaluate(model, candidate):
    p = candidate["projection"]
    audit = p["scalar_fold_audit"]
    q = 2**audit["field_bits"]
    stages = copy.deepcopy(audit["stages"])
    for stage in stages:
        rho = stage["occupied_column_degree"] / stage["column_length"]
        stage["legacy_agreement"] = stage["agreement"]
        # Keep the slack, but place it above the actual rate including
        # encoding randomness, rather than the message-only rate.
        stage["agreement"] = (math.sqrt(rho) if model == "johnson" else rho) + stage["eta"]
        if stage["agreement"] >= 1:
            raise ValueError("occupied-rate agreement is vacuous")
    rows = [r for stage in stages for r in terms(model, stage, q)]
    old_proximity = 2**-audit["legacy_proximity_bits"]
    old_complete = 2**-p["security"]["projected_complete_interactive_knowledge_bits"]
    other = old_complete - old_proximity
    assert other >= 0
    # Reprice the inherited STIR-shaped nonfold recurrence on the same actual
    # code and agreement. Its hiding-compiler premises remain inherited.
    queries = p["queries"]["rounds"]+[p["queries"]["final"]]
    query_g = candidate["schedule"]["query_grinding_bits"]
    ood_samples = 1 if model == "johnson" else 2
    nonfold = stages[-1]["agreement"]**queries[-1] * 2**-query_g
    nonfold_rows = []
    for index, stage in enumerate(stages[1:],1):
        d, n, a = stage["occupied_column_degree"], stage["column_length"], stage["arity"]
        agreement = stage["agreement"]
        size = list_bound(model,d,n,a,agreement)
        ood = size**2/2 * (a*d/(q-a*n-ood_samples))**ood_samples
        combination = (queries[index-1]+ood_samples-1)*affine_error(model,a*d,a*n,agreement,q)*2**-query_g
        query = stages[index-1]["agreement"]**queries[index-1]*2**-query_g
        nonfold = max(nonfold,ood,query+combination)
        nonfold_rows.append(dict(stage=index,ood_bits=bits(ood),
            combination_bits=bits(combination),query_bits=bits(query)))
    # Preserve all nonfold ledger terms. The only removed contribution is the
    # old proximity maximum, reconstructed with actual scalar transition terms.
    budget = 2**-TARGET - other
    if budget <= 0 or nonfold >= budget:
        raise ValueError("nonfold terms leave insufficient margin at the requested target")
    for row in rows:
        g = max(0, math.ceil(math.log2(row["raw_error"]/budget)))
        if g > 63:
            raise ValueError("required scalar ticket exceeds supported difficulty")
        row["proposed_grinding_bits"] = g
        row["proposed_grounded_bits"] = row["raw_bits"] + g
    old_g = candidate["schedule"]["fold_grinding_bits"]
    actual_fold = max(r["raw_error"] * 2**(-old_g if r["coordinate"] == 1 else 0) for r in rows)
    uniform_fold = max(r["raw_error"] * 2**-old_g for r in rows)
    proposed_fold = max(r["raw_error"] * 2**-r["proposed_grinding_bits"] for r in rows)
    block_count = len(audit["stages"])
    nonces = sum(r["proposed_grinding_bits"] > 0 for r in rows)
    extra_nonce_bytes = 8*(nonces-block_count)
    # Proposed encoding: one existing per-block presence bit, followed by the
    # statically known nonzero entries of a parameter-bound scalar schedule.
    # No new vector length or per-coordinate option tags are needed.
    fold_trials = sum(2**r["proposed_grinding_bits"] for r in rows if r["proposed_grinding_bits"])
    maximum_g = max(query_g, max(r["proposed_grinding_bits"] for r in rows))
    oracle_budget, permutation_size = 2**100, 2**128
    aes_factor = (1 + oracle_budget*2**maximum_g/(4*permutation_size))/(1-oracle_budget/permutation_size)
    proposed_error = other+max(nonfold,proposed_fold)
    normalized_aes = proposed_error*aes_factor + 1.5*oracle_budget/2**256
    if bits(normalized_aes) < 100:
        raise ValueError("conditional AES transfer exhausts the 100-bit margin")
    result = dict(model=model, schedule=candidate["schedule"], stages=stages, coordinates=rows,
        nonfold_stages=nonfold_rows,
        agreement_policy="legacy slack reapplied above occupied RS rate; query counts unchanged",
        status="partial_coordinate_screen_only_missing_native_zk_terms",
        native_zk_theorem_review=native_zk_gate(model, stages, q),
        current_placement_accounted_bits=bits(other+max(nonfold,actual_fold)),
        uniform_per_coordinate_accounted_bits=bits(other+max(nonfold,uniform_fold)),
        optimistic_partial_accounted_bits=bits(other+max(nonfold,proposed_fold)),
        optimistic_partial_aes_normalized_bits_at_2pow100_queries=bits(normalized_aes),
        maximum_ticket_bits=maximum_g,
        target_bits=TARGET, repriced_nonfold_and_inherited_other_bits=bits(other+nonfold),
        legacy_expected_submission_bytes=p["bytes"]["expected_compact_submission"],
        proposed_expected_submission_bytes=p["bytes"]["expected_compact_submission"]+extra_nonce_bytes,
        extra_nonce_bytes=extra_nonce_bytes, proposed_fold_nonce_count=nonces,
        legacy_fold_nonce_count=block_count, proposed_fold_nonce_trials=fold_trials,
        legacy_fold_nonce_trials=p["compute"]["expected_fold_nonce_trials"],
        proposed_total_nonce_trials=fold_trials+p["compute"]["expected_main_query_nonce_trials"],
        legacy_total_nonce_trials=p["compute"]["expected_total_nonce_trials"],
        main_queries=p["queries"]["rounds"]+[p["queries"]["final"]], mask_queries=p["queries"]["mask"])
    assert result["optimistic_partial_accounted_bits"] >= TARGET
    return result


def pinned(row):
    return all(row["schedule"][k] == v for k,v in dict(fold_arity=16,log_blowup=3,
        final_log_dimension=8,mask_log_blowup=12).items())


def main():
    source_path = OUT / "backend-shapes.json"
    source = json.loads(source_path.read_text())
    results = {}
    for model in ("capacity", "johnson"):
        admitted, rejected = [], []
        for candidate in source[model]:
            try:
                admitted.append(evaluate(model, candidate))
            except ValueError as e:
                rejected.append(dict(schedule=candidate["schedule"], error=str(e)))
        results[model] = dict(input_candidates=len(source[model]),
            certified_profiles=[], partial_screen_survivors=admitted,rejected=rejected,
            smallest_partial_projection=min(admitted,key=lambda r:r["proposed_expected_submission_bytes"],default=None),
            pinned=next((r for r in admitted if pinned(r)),None))
    output = dict(scope="Incomplete coordinate-only experiment. Native-ZK theorem review blocks every security certification. Byte targets are not approved.",
        target_bits=TARGET, backend_sha256=hashlib.sha256(source_path.read_bytes()).hexdigest(), **results)
    (OUT / "accounting.json").write_text(json.dumps(output,indent=2)+"\n")
    for model in ("capacity","johnson"):
        group=results[model]
        print(model, "certified",0,"partial screen survivors",len(group["partial_screen_survivors"]),"rejected",len(group["rejected"]))
        for label in ("smallest_partial_projection","pinned"):
            row=group[label]
            if row:
                short={k:v for k,v in row.items() if k not in ("stages","coordinates","nonfold_stages")}
                short["tickets_by_stage"]=[[r["proposed_grinding_bits"] for r in row["coordinates"] if r["stage"]==s["stage"]] for s in row["stages"]]
                print(label,json.dumps(short,indent=2))
        if group["rejected"]:
            print("first rejection",group["rejected"][0])


if __name__ == "__main__":
    main()
