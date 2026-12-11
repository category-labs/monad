"""Screen the explicit affine bound without granting late coordinates a ticket.

This is a proof-obligation diagnostic, not a new soundness model or proof-size
estimate. A lower floor on an upper-bound expression is not an attack bound.
"""
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/bchks-multilinear-transfer"


def best_possible_affine_bits(degree, rate, field_bits):
    n = degree / rate
    r = (degree - 1) / n
    # Every allowed multiplicity is >=3 and gamma>0. Dropping the positive
    # gamma term gives an optimistic floor on BCHKS25 Thm 4.6's expression.
    floor_exceptions = 2 * 3.5**5 * n / (3 * r**1.5) + 3.5 / math.sqrt(r)
    return field_bits - math.log2(floor_exceptions)


def main():
    source_path = OUT / "geometry.json"
    source = json.loads(source_path.read_text())
    rows = []
    for g in source["geometries"]:
        if "geometry_error" in g:
            continue
        first = g["stages"][0]
        dimension = 2**first["log_degree"]
        a = g["fold_arity"]
        s = int(math.log2(a))
        assert s >= 2
        rate = 2**-first["log_inverse_rate"]
        # The physical fold has a ticket only at coordinate one. As an
        # especially generous screen, even use the smaller final column code
        # for one late affine event, with no list or sumcheck term added.
        optimistic = best_possible_affine_bits(dimension / a, rate, source["field_bits_lower_bound"])
        # WHIR Thm 5.2 instead exposes codes after each individual fold. The
        # second coordinate is the earliest ungrounded one in this code.
        second = best_possible_affine_bits(dimension / 4, rate, source["field_bits_lower_bound"])
        assert optimistic < source["outer_target_bits"]
        assert second < source["outer_target_bits"]
        rows.append(dict(fold_arity=a, log_blowup=g["log_blowup"],
            final_log_dimension=g["final_log_dimension"],
            coordinate_grinding_bits=[source["fold_grinding_bits"]]+[0]*(s-1),
            optimistic_final_column_affine_bits_ceiling=optimistic,
            whir_second_coordinate_affine_bits_ceiling=second,
            status="explicit_affine_bound_cannot_certify_target_without_late_ticket"))
    result = dict(scope="Necessary accounting screen only; transfer to the current globally discounted ledger is not established",
        static_interactive_tensor_transfer="holds by BCHKS25 Thm 4.6 and BCGM26 Lemmas 4.1/4.4",
        block_grinding_transfer="not established; late prover messages can fork after a valid ticket",
        admitted_for_certified_retuning=0, retuned_complete_size=None,
        valid_geometries=len(rows), mask_choices=source["mask_log_blowups"],
        ruled_out_profiles=len(rows)*len(source["mask_log_blowups"]),
        best_optimistic_affine_bits_ceiling=max(r["optimistic_final_column_affine_bits_ceiling"] for r in rows),
        best_second_coordinate_affine_bits_ceiling=max(r["whir_second_coordinate_affine_bits_ceiling"] for r in rows),
        geometry_sha256=hashlib.sha256(source_path.read_bytes()).hexdigest(), rows=rows)
    (OUT / "screen.json").write_text(json.dumps(result, indent=2)+"\n")
    files = [source_path, Path(__file__), ROOT / "AES_GRINDING_ACCOUNTING.md",
        ROOT / "results/johnson-bounds/sources/bchks25.pdf",
        ROOT / "results/johnson-bounds/sources/bcgm26.pdf", OUT / "sources/whir.pdf",
        Path("C:/Users/peter/repo/hypercat/hypercat/src/iop/sumcheck/masked.rs"),
        Path("C:/Users/peter/repo/hypercat/hypercat/src/pcs/whir/zk.rs"),
        Path("C:/Users/peter/repo/hypercat/hypercat/src/pcs/whir/zk/verifier.rs"),
        Path("C:/Users/peter/repo/hypercat/hypercat/src/pcs/whir/zk/fold_conditioning_tests.rs"),
        Path("C:/Users/peter/repo/hypercat/hypercat/src/pcs/stir/soundness.rs"),
        Path("C:/Users/peter/repo/canopy-system/vendor/whir/src/protocols/sumcheck.rs")]
    (OUT / "source-hashes.json").write_text(json.dumps({str(p.resolve()):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}, indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k != "rows"}, indent=2))


if __name__ == "__main__":
    main()
