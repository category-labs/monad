"""Cap-frontier budget for the pinned wrapper, not a Canopy proof estimator.

Run from any directory. Uses existing shape and wire-audit JSON only. Computes
expected pruned bottom frontiers and the remaining budget for ALL cap-protocol
costs. Does not assign a security level or invent the missing cap protocol.
"""
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SHAPE = ROOT / "results/grinding-margin/selected.json"
AUDIT = ROOT / "results/aes-grinding-default/wire-audit.json"
LEDGER = ROOT / "results/aes-grinding-default/ledger.json"


def frontier(n, q, height):
    """Exact expectation for q independent uniform draws, deduplicated on wire.

    A level-l sibling is sent iff its subtree is empty and its sibling is not.
    This is the same sampling model as Hypercat's current size projection.
    """
    assert n > 0 and n & (n - 1) == 0 and 0 <= height <= n.bit_length() - 1
    return sum((n // (1 << level)) *
               ((1 - (1 << level) / n) ** q -
                (1 - (2 << level) / n) ** q)
               for level in range(height))


def explicit_frontier(indices, height):
    live = set(indices)
    total = 0
    for _ in range(height):
        total += sum((i ^ 1) not in live for i in live)
        live = {i >> 1 for i in live}
    return total


def self_check():
    # Exhaustive independent query draws, including duplicates and siblings.
    for n in (2, 4, 8):
        for q in (1, 2, 3):
            draws = list(itertools.product(range(n), repeat=q))
            for h in range(n.bit_length()):
                actual = sum(explicit_frontier(x, h) for x in draws) / len(draws)
                assert abs(actual - frontier(n, q, h)) < 1e-10


def main():
    self_check()
    selected = json.loads(SHAPE.read_text())
    shape = selected["projection"]
    audit = json.loads(AUDIT.read_text())
    ledger = json.loads(LEDGER.read_text())
    for key, value in selected["schedule"].items():
        if key in ledger["schedule"]:
            assert ledger["schedule"][key] == value, key
    assert shape["queries"]["rounds"] == ledger["schedule"]["round_queries"]
    geometry = shape["geometry"]
    queries = shape["queries"]
    trees = []

    def add(name, log_leaves, q):
        trees.append(dict(name=name, log_leaves=log_leaves, queries=q))

    for i, q in enumerate(queries["rounds"] + [queries["final"]]):
        add(f"main_{i}", geometry["main"][i]["codeword_row_log"], q)
    add("fresh_main", geometry["main"][-1]["codeword_row_log"] - 2,
        queries["final"])
    for i, mask in enumerate(geometry["masks"]):
        add(f"mask_{i}_carried", mask["codeword_row_log"], queries["mask"])
        # Group zero has separate carried/fresh trees. Other groups share one.
        if i == 0:
            add("mask_0_fresh", mask["codeword_row_log"], queries["mask"])
    assert len(trees) == 14
    for t in trees:
        t["expected_full_path_bytes"] = 32 * frontier(
            1 << t["log_leaves"], t["queries"], t["log_leaves"])
    full_paths = sum(t["expected_full_path_bytes"] for t in trees)
    assert abs(full_paths - shape["bytes"]["expected_authentication_siblings"]) < 1e-6
    baseline = shape["bytes"]["expected_compact_submission"]
    non_paths = baseline - full_paths
    rows = []
    for scope in ("source_only", "main", "masks", "all"):
        chosen = [t for t in trees if scope == "all" or
                  (scope == "source_only" and t["name"] == "main_0") or
                  (scope == "main" and t["name"].startswith("main_")) or
                  (scope == "masks" and t["name"].startswith("mask_"))]
        for h in (2, 3, 4, 6, 8, 10):
            removed = sum(t["expected_full_path_bytes"] for t in chosen)
            bottom = sum(32 * frontier(1 << t["log_leaves"], t["queries"], h)
                         for t in chosen)
            caps = sum(1 << (t["log_leaves"] - h) for t in chosen)
            unique = sum((1 << (t["log_leaves"] - h)) *
                         (1 - (1 - 1 / (1 << (t["log_leaves"] - h))) ** t["queries"])
                         for t in chosen)
            floor = baseline - removed + bottom
            rows.append(dict(
                scope=scope, bottom_height=h, replaced_trees=len(chosen),
                bottom_path_bytes=bottom, eliminated_path_bytes=removed - bottom,
                submission_before_cap_protocol_bytes=floor,
                cap_protocol_budget_for_100_KiB=102400 - floor,
                cap_protocol_budget_for_112_KiB=114688 - floor,
                cap_entries=caps, expected_opened_cap_entries=unique,
                goldilocks_five_limb_message_bytes=40 * caps,
                binary_128_two_limb_message_bytes=32 * caps,
                goldilocks_rate_1_over_16_codeword_bytes=640 * caps,
                # Hypothetical ALL-IN incremental costs, not proof forecasts.
                sensitivity_total_KiB={str(k): (floor + k * 1024) / 1024
                                       for k in (8, 16, 24, 32)}))
    print(json.dumps(dict(
        format="monad-zisk-canopy-budget-v1",
        scope="Expected byte budget; cap protocol unspecified; not a verified proof or soundness estimate",
        input_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in (SHAPE, AUDIT, LEDGER)},
        reference_commit="912805679047e1a53fb1df6ed3af2b31674c12db",
        measured_submission_bytes=[p["submission_bytes"] for p in audit["proofs"][:2]],
        baseline_expected_bytes=baseline, baseline_expected_path_bytes=full_paths,
        baseline_expected_non_path_bytes=non_paths,
        validation="exhaustive small-tree frontier check and exact reconciliation to pinned shape",
        trees=trees, rows=rows), indent=2))


if __name__ == "__main__":
    main()
