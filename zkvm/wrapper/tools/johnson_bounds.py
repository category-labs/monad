"""Compare explicit MCA bounds on exported geometry, without altering the PCS.

The BCGM first-fold test is a necessary accounting condition, not an attack
or a lower bound on the protocol's actual security. Its failure suffices to
reject a candidate without constructing later stages or fabricating a size.
"""
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/johnson-bounds"


def bcgm_log_error(degree, rate, multiplicity, generator_degree, field_bits):
    n = degree / rate
    return (math.log2(generator_degree) + 7 * math.log2(multiplicity + 0.5)
            + 2 * math.log2(n) - math.log2(3) - 1.5 * math.log2(rate) - field_bits)


def dominance_lower_ratio(degree, rate, new_factor, old_factor):
    """Uniform lower bound on BCGM/BCHKS numerical error, for every valid eta.

    See README for the derivation. Allows even real BCGM m >= 3, gives the
    newer bound its smaller multilinear factor, and retains BCHKS's exact
    reduced rate. Thus this does not depend on sampling a grid of slacks.
    """
    n = degree / rate
    reduced = (degree - 1) / n
    assert degree > 1 and 0 < rate < 1
    c, t = 15 / 7, 3.5
    return ((new_factor / old_factor) * n * t**2 * (reduced / rate)**1.5
            / (2 * c**5 + 3 * c * reduced * (1 + 1 / n) / t**4))


def check_formula():
    # Independent evaluation of Definition 9.1, and Canopy's log-k form.
    for d in (4, 1024, 2**20):
        for rate in (0.5, 0.125, 2**-12):
            n = d / rate
            direct = 10.5**7 * n**2 / (3 * rate**1.5 * 2**128)
            log_error = bcgm_log_error(d, rate, 10, 1, 128)
            assert abs(math.log2(direct) - log_error) < 1e-12
            canopy = 7 * math.log2(10.5) - math.log2(3) + 2 * math.log2(d) - 3.5 * math.log2(rate) - 128
            assert abs(log_error - canopy) < 1e-12
            # Exercise the analytic dominance inequality independently of
            # the exported grid, including real and integer multiplicities.
            for fraction in (1e-6, 0.01, 0.1, 0.9):
                eta = fraction * (1 - math.sqrt(rate))
                gamma = 1 - math.sqrt(rate) - eta
                reduced = (d - 1) / n
                mb = max(3, math.ceil(math.sqrt(reduced) / (1 - math.sqrt(reduced) - gamma)))
                t = mb + 0.5
                bchks = ((2 * t**5 + 3 * t * gamma * reduced) * n / (3 * reduced**1.5)
                         + t / math.sqrt(reduced)) / 2**128
                mc = max(3, math.sqrt(rate) / (2 * eta))
                for m in (mc, math.ceil(mc)):
                    ratio = 2**bcgm_log_error(d, rate, m, 1, 128) / bchks
                    assert ratio >= dominance_lower_ratio(d, rate, 1, 1) * (1 - 1e-12)


def main():
    check_formula()
    geometry_path = OUT / "geometry.json"
    source = json.loads(geometry_path.read_text())
    field = source["field_bits_lower_bound"]
    pow_bits = source["fold_grinding_bits"]
    rows, dominance = [], []
    for geometry in source["geometries"]:
        if "geometry_error" in geometry:
            rows.append(dict(geometry=geometry, status="invalid_geometry"))
            continue
        a = geometry["fold_arity"]
        first = geometry["stages"][0]
        d = 2**first["log_degree"] / a
        rate = 2**-first["log_inverse_rate"]
        bounds = {}
        for name, factor in (("single_affine_optimistic", 1),
                             ("multilinear", math.log2(a)), ("powers", a - 1)):
            bounds[name] = {
                "m3_bits_including_fold_grinding": pow_bits - bcgm_log_error(d, rate, 3, factor, field),
                "m10_bits_including_fold_grinding": pow_bits - bcgm_log_error(d, rate, 10, factor, field),
            }
        # Even a single affine challenge cannot meet the outer target. This
        # is stronger than merely failing the internal 101-bit target.
        assert bounds["single_affine_optimistic"]["m3_bits_including_fold_grinding"] < source["outer_target_bits"]
        rows.append(dict(geometry=geometry, status="bcgm_first_fold_bound_insufficient",
                         first_fold_degree=d, first_fold_rs_length=d / rate, bounds=bounds))
        for index, stage in enumerate(geometry["stages"]):
            degree, r = 2**stage["log_degree"], 2**-stage["log_inverse_rate"]
            # The backend uses A-1 at folds. Give BCGM its more favorable
            # log2(A) factor, even before auditing transcript composition.
            dominance.append(dict(fold_arity=a, log_blowup=geometry["log_blowup"],
                final_log_dimension=geometry["final_log_dimension"], stage=index, role="fold",
                bcgm_over_bchks_error_lower_bound=dominance_lower_ratio(degree / a, r, math.log2(a), a - 1)))
            if index:
                # Constraint batching uses powers in both calculations;
                # the common degree factor cancels in the ratio.
                dominance.append(dict(fold_arity=a, log_blowup=geometry["log_blowup"],
                    final_log_dimension=geometry["final_log_dimension"], stage=index, role="powers_combination",
                    bcgm_over_bchks_error_lower_bound=dominance_lower_ratio(degree, r, 1, 1)))
    weakest = min(dominance, key=lambda x: x["bcgm_over_bchks_error_lower_bound"])
    assert weakest["bcgm_over_bchks_error_lower_bound"] > 1
    current = json.loads((OUT / "bchks25/accounting.json").read_text())
    prior = json.loads((ROOT / "results/canopy-johnson/accounting.json").read_text())
    assert current == prior, "Backend or full-size accounting changed since the prior comparison"
    valid = [r for r in rows if r["status"] != "invalid_geometry"]
    best = max(valid, key=lambda r:r["bounds"]["multilinear"]["m3_bits_including_fold_grinding"])
    result = dict(scope="Explicit-bound and expected complete-size comparison; not an emitted proof or composed Canopy security proof",
        geometry_sha256=hashlib.sha256(geometry_path.read_bytes()).hexdigest(),
        input_parameters={k:v for k,v in source.items() if k != "geometries"},
        total_geometry_candidates=len(rows), valid_geometries=len(valid),
        full_profiles_ruled_out_by_bcgm_first_fold=len(valid)*len(source["mask_log_blowups"]),
        bcgm_admitted_profiles=0, bcgm_proof_size=None,
        best_bcgm_first_fold=best, uniform_dominance_minimum=weakest,
        bchks_and_pointwise_minimum={"admitted_profiles":current["admitted_outer_profiles"],
            "best_outer":current["best_outer"], "best_four_element":current["best_four_element"],
            "exact_match_to_prior_accounting":True},
        geometry_results=rows, dominance_checks=dominance)
    (OUT / "comparison.json").write_text(json.dumps(result, indent=2)+"\n")
    files = [geometry_path, OUT / "bchks25/backend-shapes.json", OUT / "bchks25/accounting.json",
             Path(__file__), ROOT / "tools/canopy_johnson.py", ROOT / "tools/canopy_shared_mask.py",
             ROOT / "adapter/src/bin/johnson_bound_geometry.rs", ROOT / "adapter/src/bin/size_sweep.rs",
             Path("C:/Users/peter/repo/hypercat/hypercat/src/pcs/stir/soundness.rs"),
             Path("C:/Users/peter/repo/hypercat/hypercat/src/pcs/whir/soundness.rs"),
             Path("C:/Users/peter/repo/canopy-system/vendor/whir/src/protocols/params/regime.rs")]
    files += list((OUT / "sources").glob("*.pdf"))
    (OUT / "source-hashes.json").write_text(json.dumps({str(p.resolve()):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}, indent=2)+"\n")
    print(json.dumps(dict(valid_geometries=len(valid), bcgm_admitted=0,
        best_bcgm_first_fold=best, uniform_dominance_minimum=weakest,
        bchks_best_outer_bytes=current["best_outer"]["expected_bytes"],
        bchks_best_joined_bytes=current["best_four_element"]["joined_expected_bytes"],
        exact_match_to_prior_accounting=True), indent=2))


if __name__ == "__main__":
    main()
