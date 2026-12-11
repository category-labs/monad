import json
from pathlib import Path
import sys

proof_report, public_path = (Path(p) for p in sys.argv[1:])
profile = json.loads(proof_report.read_bytes())
schedule = profile["ledger"]["schedule"]
n = schedule["row_variables"]
witness_columns = schedule["witness_columns"]
fixed_columns = schedule["fixed_columns"]
flattened_variables = n + (witness_columns - 1).bit_length()
group_count = min(
    (1 << log for log in range(flattened_variables.bit_length())),
    key=lambda groups: groups + (flattened_variables + groups - 1) // groups,
)
assert (flattened_variables, group_count) == (26, 4)
group_variables = group_count.bit_length() - 1
group_bits = (flattened_variables + group_count - 1) // group_count
first_degree = max(group_count + 2, 2 * schedule["gate_degree"] + 1)
first_rounds = flattened_variables * first_degree
second_rounds = (flattened_variables + group_variables) * (2 * group_bits + 1)
outer_words = first_rounds + group_count + 1 + second_rounds + group_bits + 2 + witness_columns + fixed_columns
assert outer_words == 624
outer_prefix = 4 + 36 + 16 * outer_words
header = 60
statement = 209
proofs = []
for report in profile["proofs"]:
    number = report["number"]
    submission_bytes = (public_path / f"submission-{number}.bin").stat().st_size
    proof_bytes = submission_bytes - header - statement
    assert submission_bytes == report["submission_bytes"]
    assert proof_bytes == report["proof_bytes"] and proof_bytes > outer_prefix
    proofs.append({
        "number": number,
        "submission_bytes": submission_bytes,
        "proof_bytes": proof_bytes,
        "pcs_suffix_bytes": proof_bytes - outer_prefix,
    })
ledger = {
    "outer_field_words": outer_words,
    "outer_magic_bytes": 4,
    "outer_grouped_root_bytes": 36,
    "outer_prefix_bytes": outer_prefix,
    "submission_header_bytes": header,
    "submission_statement_bytes": statement,
    "fixed_non_pcs_bytes_in_submission": outer_prefix + header + statement,
    "proofs": proofs,
}
(public_path / "proof-byte-ledger.json").write_text(json.dumps(ledger, indent=2) + "\n")
print(json.dumps(ledger))
