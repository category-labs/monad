"""Small algebra-only checks for query budgets and Merkle entropy slack.

This does not decode proofs, recover witnesses, or query a real commitment.
"""
import json
from pathlib import Path

P = 18446744069414584321


def rank(rows):
    a = [list(row) for row in rows]
    pivot = 0
    for j in range(len(a[0]) if a else 0):
        k = next((k for k in range(pivot, len(a)) if a[k][j] % P), None)
        if k is None:
            continue
        a[pivot], a[k] = a[k], a[pivot]
        inv = pow(a[pivot][j], -1, P)
        a[pivot] = [(v * inv) % P for v in a[pivot]]
        for k in range(len(a)):
            if k != pivot:
                scale = a[k][j]
                a[k] = [(x - scale * y) % P for x, y in zip(a[k], a[pivot])]
        pivot += 1
        if pivot == len(a):
            break
    return pivot


def rows(points, start, count):
    return [[pow(x, j, P) for j in range(start, start + count)] for x in points]


def main():
    message, query = 16, [2, 6, 10]
    expanded = list(range(1, 13))  # Three disjoint four-value fresh leaves.
    seed = rows(query, message, 3)
    seed_expanded = rows(expanded, message, 3)
    full_expanded = rows(expanded, 0, message + 3)
    assert rank(seed) == 3
    assert rank(seed_expanded) == 3
    assert rank(full_expanded) == 12
    extra_one = rank(rows(query + [14], message, 4)) - rank(rows(query, message, 4))
    extra_two = rank(rows(query + [14, 15], message, 5)) - rank(rows(query, message, 5))
    assert extra_one == 1 and extra_two == 2
    result = {
        "scope": "algebra only; no emitted proof or Merkle attack",
        "fresh_leaf_width_four": {"query_rows": 3, "exposed_rows": 12,
                                  "random_image_rank": 3, "total_image_rank": 12,
                                  "unmasked_linear_dimensions": 9},
        "fresh_leaf_width_one": {"exposed_rows": 3, "random_image_rank": 3},
        "one_spare_seed": {"new_unqueried_row_conditional_rank": extra_one},
        "two_spare_seeds": {"two_unqueried_rows_conditional_rank": extra_two},
        "compiler_requirement": "Domain-separated node addresses avoid hidden-input equality across nodes; residual entropy alone is not a complete compiler proof.",
    }
    out = Path(__file__).resolve().parents[1] / "results/old-masking-repair/privacy-rank.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
