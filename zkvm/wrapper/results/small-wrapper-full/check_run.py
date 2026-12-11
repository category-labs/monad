"""Reconcile emitted sizes and public verification without claiming certification."""
import json, sys
from pathlib import Path
run, verify = map(Path, sys.argv[1:])
report = json.loads((run / "prove-report.json").read_text())
assert report == json.loads((run / "output/prove-report.json").read_text())
assert report["fresh_witness_and_mask_roots"]
ledger = report["ledger"]
assert ledger["profile"] == "monad-zisk-small-wrapper-indexed-v2-uniform30"
assert ledger["certification"] is False and ledger["legacy_calculator_used"] is False
schedule = ledger["schedule"]
for name, expected in {"main_degrees":[1048605,65551,4107,266],"main_seed_coefficients":[29,15,11,10],"main_log_rows":[23,22,21,20],"mask_message_coefficients":[181,31,17,13],"mask_lanes":[4,1,1,1],"coset_roots":[7,2,3,4],"coset_power":64,"fold_arity":16,"leaf_group_size":16,"private_mask_elements":659,"static_message_elements":724,"main_queries":[27,13,9,8],"mask_queries":20,"mask_seed_coefficients":22,"mask_log_rows":16,"fresh_main_leaf_group_size":1,"outer_tickets":28,"pcs_tickets":29,"total_tickets":57,"instance_nonce_bytes":32,"prefix_grinding_bits":30,"query_grinding_bits":30}.items():
    assert schedule[name] == expected, (name, schedule[name])
assert ledger["fixed_pcs_bytes"] == 20856
assert ledger["conditional_event_ledger"]["exact_wire_bound"]["maximum_complete_submission_bytes"] == 118760
proofs = report["proofs"]
assert len(proofs) == 2
for i, proof in enumerate(proofs):
    assert (verify / f"submission-{i}.bin").stat().st_size == proof["submission_bytes"]
    assert (verify / f"submission-full-{i}.bin").stat().st_size == proof["full_submission_bytes"]
    assert proof["full_submission_bytes"] - proof["submission_bytes"] == proof["fresh_value_savings_bytes"] > 0
for name in ["verify-and-test-0.json", "verify-1.json", "verify-full-0.json", "verify-full-1.json"]:
    checked = json.loads((verify / name).read_text())
    assert checked["verified"] and checked["public_material_only"], name
    assert checked["ledger"] == ledger and checked["package_sha256"] == report["package_sha256"], name
    assert checked["proof_encoding"] == ("full" if "full" in name else "compact"), name
negative = json.loads((verify / "verify-and-test-0.json").read_text())["negative_checks"]
assert {"changed_statement","changed_program_key","altered_proof_at_four_offsets","truncated_and_trailing_proof","wrong_registration","positive_replay_after_rejections"} <= set(negative)
assert (verify / "submission-0.bin").read_bytes() != (verify / "submission-1.bin").read_bytes()
summary = {"execution_status":"completed", "certification":False, "security_interpretation":"conditional event ledger; replay is not a proof of zero knowledge or soundness", "proofs":proofs, "stages":report["stages"], "public_verifications":4, "negative_checks":negative, "within_exact_model_bound":all(p["submission_bytes"] <= 118760 for p in proofs), "maximum_complete_submission_bytes":118760, "both_compact_submissions_below_128_kib":all(p["submission_bytes"] < 128*1024 for p in proofs), "margin_bytes":[128*1024-p["submission_bytes"] for p in proofs]}
print(json.dumps(summary,indent=2))
assert summary["both_compact_submissions_below_128_kib"], "full proof missed strict 128 KiB target"
assert summary["within_exact_model_bound"], "emitted compact submission exceeds the exact model bound"
