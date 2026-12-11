"""Reconcile the wire audit with public acceptance receipts and size targets."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    audit = json.loads((HERE / "wire-audit.json").read_text())
    records = []
    for proof, receipt_name in zip(
        audit["proofs"], ("verify-and-test-0.json", "verify-1.json"), strict=True
    ):
        receipt = json.loads(
            (HERE.parent / "first-message-full" / receipt_name).read_text()
        )
        assert receipt["verified"] and receipt["public_material_only"]
        assert proof["package_sha256"] == receipt["package_sha256"]
        assert proof["submission_bytes"] == receipt["submission_bytes"]
        assert sum(proof["pcs_categories_bits"].values()) == proof["pcs_bytes"] * 8
        assert proof["pcs_bytes"] + 10293 == proof["submission_bytes"]
        categories = proof["pcs_categories_bytes"]
        records.append({
            "submission_bytes": proof["submission_bytes"],
            "submission_sha256": proof["sha256"],
            "package_sha256": proof["package_sha256"],
            "public_receipt": "../first-message-full/" + receipt_name,
            "category_bytes": {
                "outer_and_submission": 10293,
                "merkle_siblings": categories["merkle_siblings"],
                "opened_values": categories["opened_values"],
                "terminal_disclosures": sum(v for k, v in categories.items()
                                            if k.startswith("revealed_")),
                "remaining_pcs": sum(v for k, v in categories.items()
                                     if not k.startswith("revealed_")
                                     and k not in ("merkle_siblings", "opened_values")),
            },
            "comparison_128_kib_objective_gap_bytes": proof["submission_bytes"] - 128 * 1024,
            "comparison_192_kib_ceiling_gap_bytes": proof["submission_bytes"] - 192 * 1024,
            "hypothetical_zero_sibling_bytes": proof["submission_bytes"] - categories["merkle_siblings"],
        })
        assert sum(records[-1]["category_bytes"].values()) == proof["submission_bytes"]
    result = {
        "format": "monad-zisk-communication-summary-v1",
        "scope": "Byte audit of two previously accepted proofs, not new proving runs. Receipt matching checks sizes and package IDs; hashes identify the audited binaries.",
        "security_profile": "Existing conditional 100-bit comparison; not the planned 128-bit profile.",
        "proofs": records,
    }
    (HERE / "summary.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
