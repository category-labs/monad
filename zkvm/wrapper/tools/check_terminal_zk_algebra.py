#!/usr/bin/env python3
"""Exact toy algebra and size checks, not a backend or security certification."""

import argparse
import hashlib
import json
from pathlib import Path
import random

from check_joint_leaf_masks import power, rank_mod
from plonky2_terminal_zk_cost import calculate


def evaluation_column(exponent):
    return [*power((0, 1), exponent),
            *(pow(x, exponent, 97) for x in range(2, 9))]


def check_algebra():
    p, n, h = 97, 128, 9
    offsets = [j * (n - h) for j in range(8)] + [7 * n]
    gaps = [b - a for a, b in zip(offsets, offsets[1:])]
    assert all(0 < gap and gap + h <= n for gap in gaps)
    matrix = [[0] * (8 * h) for _ in range(9 * h)]
    for boundary, gap in enumerate(gaps):
        for coefficient in range(h):
            plus = evaluation_column(gap + coefficient)
            minus = evaluation_column(coefficient)
            for lane in range(h):
                col = boundary * h + coefficient
                matrix[boundary * h + lane][col] = plus[lane]
                matrix[(boundary + 1) * h + lane][col] = -minus[lane] % p
    rank = rank_mod(matrix, p)
    assert rank == 8 * h
    for seed in range(32):
        rng = random.Random(seed)  # Algebra fixtures, never prover randomness.
        original = [rng.randrange(p) for _ in range(8 * n)]
        chunks = [[0] * n for _ in range(9)]
        for j, (begin, end) in enumerate(zip(offsets, [*offsets[1:], 8 * n])):
            chunks[j][:end - begin] = original[begin:end]
        for j, gap in enumerate(gaps):
            for k in range(h):
                mask = rng.randrange(p)
                chunks[j][gap + k] = (chunks[j][gap + k] + mask) % p
                chunks[j + 1][k] = (chunks[j + 1][k] - mask) % p
        restored = [0] * (8 * n)
        for offset, chunk in zip(offsets, chunks, strict=True):
            for k, value in enumerate(chunk):
                restored[offset + k] = (restored[offset + k] + value) % p
        assert restored == original
    # (X^n-z^n)/(X-z) has degree n-1 even though X^n has degree n.
    z = 3
    quotient = [pow(z, n - 1 - k, p) for k in range(n)]
    reconstructed = [0] * (n + 1)
    reconstructed[0] = pow(z, n, p)
    for k, value in enumerate(quotient):
        reconstructed[k] = (reconstructed[k] - z * value) % p
        reconstructed[k + 1] = (reconstructed[k + 1] + value) % p
    assert reconstructed == [0] * n + [1]
    return {
        "field": 97, "degree_bound": n, "overlap_dimension": h,
        "evaluation_coordinates": "one quadratic point and seven base points",
        "boundary_rank": rank, "required_kernel_dimension": 8 * h,
        "reconstruction_cases": 32,
        "divided_difference_degree_slack_identity": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    raw = args.report.read_bytes()
    costs = calculate(json.loads(raw))
    assert costs["candidates"]["d12-folds3-3"]["complete_bound_bytes"] == 38319
    assert costs["candidates"]["d13-folds4-3"]["complete_bound_bytes"] == 39915
    for item in costs["masking"].values():
        bounds = item["log2_error_upper_bounds"]
        for name in ("chunk_replacement", "additive_permutation",
                     "additive_scalar_branch", "joint_wires"):
            assert bounds[name] < -139
        assert bounds["sum"] < -109
    result = {
        "status": "passed", "algebra": check_algebra(),
        "all_six_frozen_ledgers_reproduced": True,
        "report_sha256": hashlib.sha256(raw).hexdigest(),
        "new_backend_proof_generated": False,
        "security_certification": False,
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8", newline="\n")
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
