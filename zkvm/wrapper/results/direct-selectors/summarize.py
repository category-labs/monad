"""Reconcile compact proofs and paired full encodings with verifier receipts."""
import json
from pathlib import Path
from statistics import mean

root = Path(__file__).resolve().parent
read = lambda name: json.loads((root / name).read_text())
report = read('prove-report.json')
audit = read('wire-audit.json')['proofs']
pairs = read('pair-audit.json')['pairs']
compact_receipts = [read('verify-and-test-0.json'), read('verify-1.json')]
full_receipts = [read('verify-full-0.json'), read('verify-full-1.json')]
baseline = json.loads((root.parent / 'compact-values/summary.json').read_text())
baseline_ledger = json.loads((root.parent / 'compact-values/ledger.json').read_text())
ledger = report['ledger']
for key in ('achieved_soundness_bits', 'achieved_honest_verifier_privacy_bits', 'error_bound_bits', 'agreement_id'):
    assert ledger[key] == baseline_ledger[key], key
assert ledger['schedule']['source_commitment_groups'] == [3]
assert ledger['schedule']['actual_claims'] == 5
assert ledger['schedule']['maximum_claims'] == 10
assert read('manifest.json')['fixed_commitments'] == []
assert read('frozen-baseline.json')['verified']

for i, proof in enumerate(report['proofs']):
    compact, full = audit[i], audit[i+2]
    c, f = compact_receipts[i], full_receipts[i]
    assert c['verified'] and f['verified'] and c['public_material_only'] and f['public_material_only']
    assert c['ledger'] == f['ledger'] == report['ledger']
    assert proof['submission_bytes'] == c['submission_bytes'] == compact['submission_bytes']
    assert proof['full_submission_bytes'] == f['submission_bytes'] == full['submission_bytes']
    assert (proof['full_submission_bytes'] - proof['submission_bytes'] ==
            proof['fresh_value_savings_bytes'] == pairs[i]['exact_bytes_removed'])
    assert compact['sha256'] == pairs[i]['compact_sha256']
    assert full['sha256'] == pairs[i]['full_sha256']
    for wire, receipt in ((compact, c), (full, f)):
        assert wire['package_sha256'] == receipt['package_sha256'] == report['package_sha256']
        assert wire['rounds'][0]['source_openings'] == 3
        assert wire['outer_prefix_bytes'] == 9944
        assert sum(wire['pcs_categories_bits'].values()) == wire['pcs_bytes'] * 8
        assert wire['pcs_bytes'] + wire['outer_prefix_bytes'] + wire['submission_overhead_bytes'] == wire['submission_bytes']
full_new = read('verify-full-new.json')
assert full_new['verified'] and full_new['public_material_only']
assert full_new['ledger'] == report['ledger']
assert full_new['package_sha256'] == report['package_sha256']
assert full_new['submission_bytes'] == full_receipts[0]['submission_bytes']
timing = dict(line.split('=',1) for line in (root/'prove.time').read_text().splitlines())
assert timing['exit_status'] == '0'
sizes = [p['submission_bytes'] for p in report['proofs']]
full_sizes = [p['full_submission_bytes'] for p in report['proofs']]
proving = [p['proving_seconds'] for p in report['proofs']]
summary = {
    'format': 'monad-zisk-direct-selectors-full-v1',
    'scope': 'Two sequential single-core wrapper proof calls, internally profiled; not benchmark medians. Source ZisK proof/witness supplied. Same logical proof encoded both ways.',
    'compact_submission_bytes': sizes,
    'compact_submission_kib': [x/1024 for x in sizes],
    'paired_full_submission_bytes': full_sizes,
    'compact_codec_savings_bytes': [f-c for f,c in zip(full_sizes,sizes)],
    'compact_codec_savings_percent_of_paired_full': 100*(1-mean(sizes)/mean(full_sizes)),
    'objective_128_kib_gap_bytes': [x-128*1024 for x in sizes],
    'proving_seconds': proving,
    'mean_proving_seconds': mean(proving),
    'previous_mean_proving_seconds': baseline['mean_proving_seconds'],
    'proving_change_percent_vs_previous': 100*(mean(proving)/baseline['mean_proving_seconds']-1),
    'compact_verify_seconds': [r['verify_seconds'] for r in compact_receipts],
    'mean_compact_verify_seconds': mean(r['verify_seconds'] for r in compact_receipts),
    'cold_verifier_load_seconds': [r['cold_load_seconds'] for r in compact_receipts],
    'new_verifier_full_seconds_both': [r['verify_seconds'] for r in full_receipts],
    'new_verifier_full_seconds': full_new['verify_seconds'],
    'first_compact_submission_elapsed_seconds': report['proofs'][0]['elapsed_to_submission_seconds'],
    'cold_two_proof_process_wall_seconds': float(timing['elapsed_seconds']),
    'peak_rss_kib': int(timing['peak_rss_kib']),
    'new_verifier_accepts_both_encodings': True,
    'frozen_verifier_accepts_original_baseline': True,
    'numeric_security_bounds_unchanged': True,
    'selector_table_binding_included_in_aggregate_authentication_assumption': True,
    'negative_checks': compact_receipts[0]['negative_checks'],
    'package_sha256': report['package_sha256'],
    'stages': report['stages'],
    'previous_compact_submission_bytes': baseline['compact_submission_bytes'],
    'reduction_vs_previous_run_bytes': [old-new for old,new in zip(baseline['compact_submission_bytes'], sizes)],
    'mean_size_reduction_percent': 100*(1-mean(sizes)/mean(baseline['compact_submission_bytes'])),
    'previous_preprocessing_seconds': baseline['stages']['preprocessing_seconds'],
    'previous_first_submission_seconds': baseline['first_compact_submission_elapsed_seconds'],

}
(root/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
