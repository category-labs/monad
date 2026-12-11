#!/usr/bin/env python3
"""Screen affine terminal profiles, then validate shortlisted error bounds."""

import argparse
from decimal import Decimal, ROUND_CEILING, getcontext
from functools import cache
import itertools
import json
import math

from plonky2_joint_mask_cost import frontier

getcontext().prec = 88
BASE = Decimal((1 << 64) - (1 << 32) + 1)
FIELD = BASE ** 2
TARGET = Decimal(2) ** -100
WORK_BITS = (24, 32, 36, 40)


def ceil_decimal(value):
    return int(value.to_integral_value(rounding=ROUND_CEILING))


def stages_for(n, domain, folds):
    product = 1
    slack = 0
    for bits in folds:
        product <<= bits
        slack += bits * product
    initial = n + 10 + (-n - 10 - slack) % product
    degree = initial
    stages = [(domain, degree - 1, 10)]
    threshold_loss = 10 / domain
    for bits in folds:
        domain >>= bits
        degree = (degree >> bits) + bits
        stages.append((domain, degree - 1, bits))
        threshold_loss += bits / domain
    return initial, degree, stages, threshold_loss


@cache
def packet_bounds(log_domain, folds, queries, final_degree):
    """Historical compact ledger, including its index and opening framing."""
    boundary = frontier(log_domain, 0, queries)
    full = (75 + 16 * 208 + 8 * 220 * queries + 100 * boundary
            + 8 * queries + 309 + 16 * final_degree)
    omitted = 16 * 43 + 8 * 43 * queries + 25 * boundary + queries
    height = log_domain
    for bits in folds:
        height -= bits
        count = min(queries, 1 << height)
        full += 16 * count * ((1 << bits) - 1) + 25 * frontier(height, 0, queries)
        full += count + 25
    return full, full - omitted


def moments(k):
    first = k * (k + 1) // 2
    return first, first * (2 * k + 1) // 3


@cache
def affine_bound(v, largest_degree, levels, agreement):
    """Theorems 4.10, 5.1 and 5.2, with a common threshold within a group."""
    caps = tuple(sorted({round(5 * 1.025 ** k) for k in range(460)
                         if 5 * 1.025 ** k <= 300_000}))
    for multiplicity in (*range(1, 31), 40, 48, 64, 80, 96, 128, 160, 192, 256):
        for cap in caps:
            remaining = multiplicity * agreement - cap
            monomials = min(cap, (remaining - 1) // largest_degree)
            if monomials < 1:
                break
            j1, j2 = moments(monomials)
            level = min(monomials, multiplicity - 1)
            s1, s2 = moments(level)
            lhs = ((monomials + 1) * remaining * (cap + 1)
                   - (remaining + largest_degree * (cap + 1)) * j1
                   + largest_degree * j2)
            rhs = v * ((level + 1) * multiplicity * (cap + 1)
                       - (multiplicity + cap + 1) * s1 + s2)
            if lhs <= rhs:
                continue
            errors = []
            for offset in range(levels):
                degree = largest_degree - offset
                monomials = min(cap, (remaining - 1) // degree)
                j1, j2 = moments(monomials)
                level = min(monomials, multiplicity - 1)
                s1, s2 = moments(level)
                lhs = ((monomials + 1) * remaining * (cap + 1)
                       - (remaining + degree * (cap + 1)) * j1 + degree * j2)
                rhs = v * ((level + 1) * multiplicity * (cap + 1)
                           - (multiplicity + cap + 1) * s1 + s2)
                midpoint = ceil_decimal((agreement + Decimal(v * degree).sqrt()) / 2) - 1
                if (lhs <= rhs or midpoint ** 2 <= v * (degree + 1)
                        or FIELD <= v * (v - 1) // 2):
                    break
                persistent = v * (midpoint - degree - 1) // (midpoint ** 2 - v * (degree + 1))
                adjustment = v * (agreement - 1 - degree) // ((agreement - 1) ** 2 - v * degree)
                remainder = (cap ** 2 + 4 * degree ** 2 * monomials ** 2 * cap ** 3
                             * (Decimal(v) / (agreement - midpoint)) ** 2) / FIELD ** 2
                errors.append(Decimal(persistent + adjustment) / FIELD + remainder)
            if len(errors) == levels:
                return multiplicity, cap, levels * max(errors)
    return None


@cache
def verify_candidate(n, rate, folds, work, agree, query):
    domain = n << rate
    initial, final, stages, _ = stages_for(n, domain, folds)
    rho = Decimal(initial - 1) / domain
    agree = Decimal(agree)
    start = ceil_decimal(agree * domain) - 10
    density = Decimal(start) / domain
    if density ** 2 <= rho or start <= initial:
        return None
    candidates = int((density - rho) / (density ** 2 - rho))
    coeff = {
        "permutation": Decimal(candidates * 74 * n) / FIELD,
        "quotient": candidates * (134 / BASE) ** 2,
        "deep": Decimal(candidates * (9 * initial - 1)) / (FIELD - n - domain),
    }
    threshold = agree + Decimal(10) / domain
    params = []
    for i, (size, degree, levels) in enumerate(stages):
        a = start if i == 0 else ceil_decimal(agree * size)
        bound = affine_bound(size, degree, levels, a)
        if bound is None:
            return None
        if i:
            threshold += Decimal(levels) / size
        mult, cap, error = bound
        coeff["batch" if i == 0 else f"fold_{i}"] = error
        params.append({"domain": size, "largest_degree": degree, "levels": levels,
                       "agreement": a, "multiplicity": mult, "interpolation_cap": cap})
    coeff["work_and_query"] = Decimal(2) ** -work * threshold ** query
    error = sum(coeff.values())
    if error > TARGET:
        return None
    full, derived = packet_bounds((domain - 1).bit_length(), folds, query, final)
    return {
        "trace_rows": n, "rate_bits": rate, "lde_points": domain,
        "fold_bits": folds, "queries": query, "work_bits": work,
        "expected_unbounded_work_trials": 1 << work,
        "agreement": str(agree), "final_agreement": str(threshold),
        "initial_strict_degree": initial, "final_strict_degree": final,
        "list_bound": candidates, "affine_parameters": params,
        "field_and_trial_coefficients": {k: str(v) for k, v in coeff.items()},
        "coefficient_bits": float(-error.ln() / Decimal(2).ln()),
        "full_bytes": full, "derived_fixed_bytes": derived,
        "dense_wire_gib": 135 * 8 * domain / (1 << 30),
    }


def screen():
    # Use floating-point values only to shortlist profiles. Validate each selected row.
    shapes = [f for arity_count in (1, 2, 3)
              for f in itertools.product(range(1, 7), repeat=arity_count)
              if sum(f) <= 11]
    records = {n: {} for n in (4096, 8192)}
    for n in records:
        degree_bits = n.bit_length() - 1
        for rate in range(4, 33 - degree_bits):
            domain = n << rate
            shortlists = {work: [] for work in WORK_BITS}
            for folds in shapes:
                initial, final, _, loss = stages_for(n, domain, folds)
                rho = (initial - 1) / domain
                root = math.sqrt(rho)
                best = {}
                for i in range(111):
                    agree = float(f"{root * (1.01 + .036 * i):.7g}")
                    density = (math.ceil(agree * domain) - 10) / domain
                    if density <= root or agree + loss >= 1:
                        continue
                    candidates = math.floor((density - rho) / (density * density - rho))
                    error = candidates * (74 * n + 134 ** 2 + 9 * initial - 1) / 2 ** 128
                    residual = 2 ** -100 - error
                    if residual <= 0:
                        continue
                    for work in WORK_BITS:
                        query = math.ceil(math.log2(residual * 2 ** work) / math.log2(agree + loss))
                        if query < 1 or query > 32:
                            continue
                        total = error + 2 ** -work * (agree + loss) ** query
                        entry = (query, total, str(agree))
                        if work not in best or entry < best[work]:
                            best[work] = entry
                for work, (query, total, agree) in best.items():
                    bounds = packet_bounds(degree_bits + rate, folds, query, final)
                    shortlists[work].append((bounds[1], bounds[0], total, folds, query, agree))
            for work, possible in shortlists.items():
                verified = []
                for metric in (0, 1):
                    for entry in sorted(possible, key=lambda row: (row[metric], row[2])):
                        _, _, _, folds, query, agree = entry
                        result = verify_candidate(n, rate, folds, work, agree, query)
                        if result is not None:
                            verified.append(result)
                            break
                if verified:
                    records[n][(rate, work)] = verified
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    records = screen()
    winners = []
    for n, rows in records.items():
        for work in WORK_BITS:
            for cap in (14, 32):
                eligible = [r for (rate, bits), pair in rows.items()
                            if bits == work and rate <= cap for r in pair]
                for metric in ("full_bytes", "derived_fixed_bytes"):
                    if eligible:
                        winners.append({"maximum_rate_bits": cap, "metric": metric,
                                        **min(eligible, key=lambda r: r[metric])})
    result = {
        "method": "Finite affine bounds of arXiv:2611.15128v2, Theorems 4.10, 5.1 and 5.2",
        "scope": "100-bit coefficient before group budgets, Merkle, statement binding or recursion",
        "encoding": "Conservative historical compact framing, including indices and opening markers",
        "grid": {"rate_bits": [4, "32-log2(n)"], "fold_count": [1, 3],
                 "fold_bits": [1, 6], "max_sum_fold_bits": 11,
                 "agreement_multiplier": "1.01 + 0.036*i, 0<=i<=110",
                 "shortlisting": "One best count and preliminary margin per fold shape and work setting"},
        "work_bits": WORK_BITS, "winners": winners,
        "validated_by_rate": [r for rates in records.values() for pair in rates.values()
                              for r in pair[:1]],
    }
    with open(args.output, "w", encoding="utf-8", newline="\n") as output:
        json.dump(result, output, indent=2)
        output.write("\n")


if __name__ == "__main__":
    main()
