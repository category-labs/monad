"""Check proposed overlap identities, mask ranks, and numerical accounting.

Algebra vectors only: this is not a Plonky2 proof or security certification.
"""
import argparse
import itertools
import json
import math
import random
from pathlib import Path


def rank_mod(rows, modulus):
    a = [row[:] for row in rows]
    pivot_row = 0
    for col in range(len(a[0])):
        pivot = next((r for r in range(pivot_row, len(a)) if a[r][col]), None)
        if pivot is None:
            continue
        a[pivot_row], a[pivot] = a[pivot], a[pivot_row]
        inverse = pow(a[pivot_row][col], -1, modulus)
        a[pivot_row] = [(v * inverse) % modulus for v in a[pivot_row]]
        for r in range(len(a)):
            if r != pivot_row and a[r][col]:
                factor = a[r][col]
                a[r] = [(x - factor * y) % modulus
                        for x, y in zip(a[r], a[pivot_row], strict=True)]
        pivot_row += 1
        if pivot_row == len(a):
            break
    return pivot_row


def multiply(a, b):
    return ((a[0] * b[0] + 5 * a[1] * b[1]) % 97,
            (a[0] * b[1] + a[1] * b[0]) % 97)


def power(a, exponent):
    result = (1, 0)
    while exponent:
        if exponent & 1:
            result = multiply(result, a)
        a = multiply(a, a)
        exponent >>= 1
    return result


def evaluate_basis(exponent):
    return [*power((0, 1), exponent), pow(2, exponent, 97)]


def check():
    p, n, h = 97, 64, 3
    assert pow(5, (p - 1) // 2, p) == p - 1
    offsets = [i * (n - h) for i in range(8)] + [7 * n]
    gaps = [b - a for a, b in zip(offsets, offsets[1:])]
    assert all(0 < d and d + h <= n for d in gaps)
    for seed in range(64):
        rng = random.Random(seed)  # Algebra vectors; never prover randomness.
        quotient = [rng.randrange(p) for _ in range(8 * n)]
        chunks = [[0] * n for _ in range(9)]
        for j, (begin, end) in enumerate(zip(offsets, [*offsets[1:], 8 * n])):
            chunks[j][:end - begin] = quotient[begin:end]
        for j, gap in enumerate(gaps):
            for k in range(h):
                value = rng.randrange(p)
                chunks[j][gap + k] = (chunks[j][gap + k] + value) % p
                chunks[j + 1][k] = (chunks[j + 1][k] - value) % p
        reconstructed = [0] * (8 * n)
        for offset, chunk in zip(offsets, chunks, strict=True):
            for k, value in enumerate(chunk):
                reconstructed[offset + k] = (reconstructed[offset + k] + value) % p
        assert reconstructed == quotient

    # One quadratic point and one base point impose three scalar conditions.
    matrix = [[0] * (8 * h) for _ in range(9 * h)]
    for boundary, gap in enumerate(gaps):
        for coefficient in range(h):
            col = boundary * h + coefficient
            plus = evaluate_basis(gap + coefficient)
            minus = evaluate_basis(coefficient)
            for lane in range(h):
                matrix[boundary * h + lane][col] = plus[lane]
                matrix[(boundary + 1) * h + lane][col] = (-minus[lane]) % p
    independent_rank = rank_mod(matrix, p)
    reused_matrix = [
        [sum(row[j * h + k] for j in range(8)) % p for k in range(h)]
        for row in matrix
    ]
    reused_rank = rank_mod(reused_matrix, p)
    assert independent_rank == 24 and reused_rank == 3

    # Uniform extension coefficients cover the full translated space.
    # Lifting base coefficients covers only an affine subspace.
    shift = (1, 2, 3, 4)
    full = {tuple((a + b) % 5 for a, b in zip(v, shift, strict=True))
            for v in itertools.product(range(5), repeat=4)}
    lifted = {((a + shift[0]) % 5, shift[1], (b + shift[2]) % 5, shift[3])
              for a, b in itertools.product(range(5), repeat=2)}
    assert len(full) == 625 and len(lifted) == 25
    old_roots = sum((-1 + 1) % 7 == 0 for alpha in range(7))
    shifted_roots = sum((-1 + alpha) % 7 == 0 for alpha in range(7))
    assert old_roots == 7 and shifted_roots == 1

    q, actual_n = 2**64 - 2**32 + 1, 2**19
    return {
        "status": "passed",
        "scope": "Algebra/rank checks of proposed masks; no backend proofs",
        "quotient_reconstruction_cases": 64,
        "evaluation_coordinates": "one quadratic point plus one base point",
        "independent_boundary_mask_rank": independent_rank,
        "reused_boundary_mask_rank": reused_rank,
        "full_extension_translation_support": len(full),
        "lifted_base_translation_support": len(lifted),
        "unshifted_cancellation_roots": old_roots,
        "shifted_cancellation_roots": shifted_roots,
        "frozen_denominator_upper_bound_bits": -math.log2(160 * actual_n / q),
        "quadratic_denominator_upper_bound_bits": -math.log2(80 * actual_n / q**2),
        "proposed_ideal_evaluation_error_upper_bound_bits":
            -math.log2(89 * actual_n / q**2 + 2**-165),
        "alternative_heuristic_at_16_work_bits": 28 * math.log2(64 / 9) + 16,
        "alternative_heuristic_at_21_work_bits": 28 * math.log2(64 / 9) + 21,
        "security_certification": False,
        "new_backend_proof_generated": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(check(), indent=2, sort_keys=True) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
