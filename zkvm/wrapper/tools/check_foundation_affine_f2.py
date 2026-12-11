#!/usr/bin/env python3
"""Check F2 on one saved profile using exact arithmetic; never search parameters."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


BASE = (1 << 64) - (1 << 32) + 1
FIELD = BASE * BASE
DOCS = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def johnson(v, a, e):
    require(a > e and a * a > v * e, "invalid Johnson list parameters")
    return v * (a - e) // (a * a - v * e)


def finite_level(v, d, a, mu, cap, equal_degree):
    require(1 <= d < v and 1 <= a < v and a * a > v * d, "invalid degree/agreement")
    require(mu > 0 and cap > 0, "invalid interpolation parameters")
    count = min(cap, (mu * a - cap - 1) // d)
    require(count >= 1, "interpolation M < 1")
    root = isqrt(v * d)
    midpoint = (a + root) // 2
    if root * root == v * d and (a + root) % 2 == 0:
        midpoint -= 1
    # Equivalent to B < (A+sqrt(v*d))/2 <= B+1, without floating point.
    lower = 2 * midpoint - a
    upper = 2 * (midpoint + 1) - a
    require(lower < 0 or lower * lower < v * d, "rounded midpoint lower endpoint")
    require(upper >= 0 and v * d <= upper * upper, "rounded midpoint upper endpoint")
    require(midpoint < a and midpoint * midpoint > v * (d + 1), "persistent-list condition")
    unknowns = sum((cap - j + 1) * (mu * a - cap - d * j) for j in range(count + 1))
    equations = v * sum((cap - j + 1) * (mu - j) for j in range(min(count, mu - 1) + 1))
    require(unknowns > equations, "strict interpolation inequality failed")
    persistent = johnson(v, midpoint, d + 1)
    extra = johnson(v, a - 1, d) if equal_degree else 0
    remainder = Fraction(cap * cap) + Fraction(
        4 * d * d * count * count * cap**3 * v * v, (a - midpoint)**2
    )
    asymmetric = (persistent * max(FIELD, v * (v - 1) // 2) + remainder) / FIELD**2
    equal_surcharge = Fraction(extra, FIELD)
    error = asymmetric + equal_surcharge
    return {
        "domain": v, "inclusive_output_degree": d, "agreement_threshold": a,
        "multiplicity": mu, "interpolation_cap": cap, "M": count, "B": midpoint,
        "interpolation_unknowns": unknowns, "interpolation_equation_bound": equations,
        "strict_interpolation_margin": unknowns - equations,
        "persistent_list_bound": persistent, "equal_degree_list_bound": extra,
        "kind": "equal_degree" if equal_degree else "asymmetric_mask",
        "asymmetric_error_exact": str(asymmetric), "degree_surcharge_exact": str(equal_surcharge),
        "error_exact": str(error),
    }


def check(source):
    data = source.read_bytes()
    saved = json.loads(data)
    candidates = [p for p in saved["profiles"] if
                  (p["trace_rows"], p["rate_bits"], p["queries"], p["work_bits"], p["fold_bits"])
                  == (8192, 11, 13, 32, [4, 3])]
    require(len(candidates) == 1, "expected exactly one fixed saved profile")
    p = candidates[0]
    n, folds = p["trace_rows"], p["fold_bits"]
    product, shift = 1, 0
    for bits in folds:
        product *= 1 << bits
        shift += bits * product
    initial = n + 10 + (-(n + 10) - shift) % product
    degrees = [initial]
    domains = [n << p["rate_bits"]]
    for bits in folds:
        arity = 1 << bits
        require(degrees[-1] % arity == 0, "nonintegral fold degree")
        require(domains[-1] % arity == 0, "nonintegral fold domain")
        degrees.append(degrees[-1] // arity + bits)
        domains.append(domains[-1] // arity)
    require(degrees == p["strict_degree_schedule"], "degree schedule mismatch")
    require(all(d < v for d, v in zip(degrees, domains)), "degree reaches domain")
    require(domains[0] <= 1 << 32, "domain exceeds base-field two-adicity")
    require(all(FIELD >= v * (v - 1) // 2 for v in domains), "Q simplification invalid")
    groups = p["affine_parameters"]
    require(len(groups) == 1 + len(folds), "group count mismatch")
    for i, g in enumerate(groups):
        require(g["domain"] == domains[i], "saved group domain mismatch")
        require(g["largest_degree"] == degrees[i] - 1, "saved inclusive degree mismatch")
        require(g["levels"] == ([10] + folds)[i], "saved level count mismatch")
    # Preserve the saved conservative thresholds, rather than reducing losses.
    threshold = Fraction(p["agreement"]) + Fraction(10, domains[0])
    batch = groups[0]
    require(batch["agreement"] > degrees[0] - 10, "F1 support too small")
    require(batch["agreement"] + 10 <= ceil_fraction(threshold * domains[0]), "batch weight threshold")
    applications = []
    sums = {}
    for j in range(1, 10):
        row = finite_level(domains[0], degrees[0] - 11 + j, batch["agreement"],
                           batch["multiplicity"], batch["interpolation_cap"], True)
        applications.append(dict(group="batch", level=j, **row))
    row = finite_level(domains[0], degrees[0] - 1, batch["agreement"],
                       batch["multiplicity"], batch["interpolation_cap"], False)
    applications.append(dict(group="batch", level=10, **row))
    sums["batch"] = sum(Fraction(r["error_exact"]) for r in applications)
    weighted = [{"stage": "batch", "threshold_exact": str(threshold),
                 "required_common_support": batch["agreement"], "loss_positions": 10}]
    for i, bits in enumerate(folds):
        group = groups[i + 1]
        require(group["agreement"] <= ceil_fraction(threshold * domains[i + 1]), "fold input threshold")
        threshold += Fraction(bits, domains[i + 1])
        require(group["agreement"] + bits <= ceil_fraction(threshold * domains[i + 1]), "fold output threshold")
        h = degrees[i] // (1 << bits)
        rows = []
        for j in range(1, bits + 1):
            row = finite_level(domains[i + 1], h + j - 1, group["agreement"],
                               group["multiplicity"], group["interpolation_cap"], True)
            rows.append(dict(group=f"fold_{i + 1}", level=j, **row))
        applications.extend(rows)
        sums[f"fold_{i + 1}"] = sum(Fraction(r["error_exact"]) for r in rows)
        weighted.append({"stage": f"fold_{i + 1}", "threshold_exact": str(threshold),
                         "required_common_support": group["agreement"], "loss_positions": bits})
    require(threshold == Fraction(p["final_agreement"]), "saved final threshold mismatch")
    require(threshold < 1, "vacuous weighted threshold")
    require(all(value <= Fraction(p["field_and_trial_coefficients"][key]) for key, value in sums.items()),
            "exact F2 bound exceeds archived conservative bound")
    counts = [{"constant_columns": c, "raw_words": c + 200, "opening_claims": c + 202,
               "padded_inputs": 512, "nonpadding_inputs": 2 * c + 402} for c in (6, 19, 55)]
    require(all(c["nonpadding_inputs"] <= 512 for c in counts), "batch capacity")
    return {
        "status": "All F2 finite hypotheses verified for the fixed saved example",
        "scope": "Public-coin affine transfer only; no complete security or application claim",
        "parameter_search": False,
        "source": source.name, "source_sha256": sha256(data).hexdigest(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "paper": "https://arxiv.org/html/2611.15128v2",
        "field_order": FIELD, "trace_rows": n, "domains": domains, "strict_degrees": degrees,
        "fold_bits": folds, "applications_checked": len(applications),
        "weighted_thresholds": weighted, "column_count_checks": counts,
        "group_errors_exact": {key: str(value) for key, value in sums.items()},
        "sum_error_exact": str(sum(sums.values())),
        "not_exceeding_archived_conservative_bounds": True,
        "applications": applications,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=DOCS / "results/plonky2-affine-derived-low-rate.json")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = check(args.source)
    require(not args.output.exists(), "output already exists; preserve prior certificates")
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: report[k] for k in ("status", "applications_checked", "parameter_search",
                                           "domains", "strict_degrees")}, indent=2))


if __name__ == "__main__":
    main()
