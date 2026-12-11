"""Verify experiment records and account for the existing selector payload."""
import hashlib
import json
import statistics
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
with tarfile.open(root / 'reports.tar.gz') as archive:
    archive.extractall(root, filter='data')
for line in (root / 'report-files.sha256').read_text().splitlines():
    digest, name = line.split('  ', 1)
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest, name
for line in (root / 'source-files.sha256').read_text().splitlines():
    digest, name = line.split('  ', 1)
    assert hashlib.sha256((repos / name).read_bytes()).hexdigest() == digest, name
probe = json.loads((root / 'probe.json').read_text())
assert probe['all_checks_passed'] and not probe['protocol_modified']
assert probe['domain_rows'] == 2**24 and probe['fixed_columns'] == 5
assert sum(probe['operations_by_coordinate']) == probe['interpolation_operations']
assert statistics.median(probe['all_five_evaluation_seconds']) == probe['median_all_five_seconds']
old = json.loads((root.parent / 'compact-values/wire-audit.json').read_text())['proofs'][:2]
accounting = []
for proof in old:
    selected = [o for o in proof['openings'] if o['name'] in
                [f'switch_0/source_{i}' for i in range(3, 8)]]
    assert len(selected) == 5
    values = sum(o['value_bytes'] for o in selected)
    siblings = sum(o['sibling_bytes'] for o in selected)
    remainder = proof['submission_bytes'] - values - siblings - 5*16
    accounting.append({
        'existing_submission_bytes': proof['submission_bytes'],
        'fixed_source_values_bytes': values,
        'fixed_source_siblings_bytes': siblings,
        'public_terminal_evaluations_bytes': 5*16,
        'accounted_existing_payload_bytes': values + siblings + 5*16,
        'subtraction_only_remainder_bytes': remainder,
        'subtraction_only_remainder_kib': remainder/1024,
        'subtraction_only_128_kib_gap_bytes': remainder - 128*1024,
        'is_new_proof_measurement': False,
    })
summary = {
    'format': 'monad-zisk-public-selector-summary-v1',
    'all_checks_passed': True,
    'protocol_modified': False,
    'selector_compile_seconds': probe['selector_compile_seconds'],
    'all_five_median_seconds': probe['median_all_five_seconds'],
    'dense_all_five_median_seconds': statistics.median(probe['dense_all_five_seconds']),
    'dense_to_graph_time_ratio': statistics.median(probe['dense_all_five_seconds']) / probe['median_all_five_seconds'],
    'interpolation_operations': probe['interpolation_operations'],
    'dense_interpolation_operations': 5 * (2**24-1),
    'retained_program_bytes': probe['retained_program_bytes'],
    'scratch_bytes': probe['scratch_bytes'],
    'program_and_scratch_mib': (probe['retained_program_bytes'] + probe['scratch_bytes']) / 2**20,
    'existing_proof_component_accounting': accounting,
    'caveat': 'Subtraction accounts for existing fields only. New grouping, transcript, paths, framing and ledger require a complete integration and a new proof run.',
}
(root / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps(summary, indent=2))
