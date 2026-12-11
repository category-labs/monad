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
baseline = json.loads((root.parent / 'grinding-margin/summary.json').read_text())
baseline_ledger = json.loads((root.parent / 'grinding-margin/ledger.json').read_text())
ledger = report['ledger']
projection = read('../grinding-margin/selected.json')['projection']
assert ledger['grinding']['algorithm'] == 'aes256-transcript-key-feedforward-v1'
assert ledger['profile'] == 'monad-zisk-conditional-full-rate-direct-selectors-aes256-v1'
assert abs(ledger['achieved_soundness_bits'] - projection['security']['projected_complete_interactive_knowledge_bits']) < 1e-10
assert ledger['achieved_soundness_bits'] >= 100
assert ledger['achieved_honest_verifier_privacy_bits'] == baseline_ledger['achieved_honest_verifier_privacy_bits']
assert ledger['agreement_id'] == baseline_ledger['agreement_id']
for name, value in dict(round_queries=[26,13,9], final_queries=7, mask_queries=7,
    fold_grinding_bits=24, query_grinding_bits=26, mask_log_blowup=12, log_blowup=3).items():
    assert ledger['schedule'][name] == value
assert read('rebuilt-baseline.json')['verified']
for name in ('wrong-profile.log','wrong-baseline-profile.log'):
    assert 'unsupported direct-selector public package' in (root/name).read_text()
assert ledger['schedule']['source_commitment_groups'] == [3]
assert ledger['schedule']['actual_claims'] == 5
assert ledger['schedule']['maximum_claims'] == 5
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
timing = dict(line.split('=',1) for line in (root/'prove.time').read_text().splitlines())
assert timing['exit_status'] == '0'
sizes = [p['submission_bytes'] for p in report['proofs']]
full_sizes = [p['full_submission_bytes'] for p in report['proofs']]
proving = [p['proving_seconds'] for p in report['proofs']]
summary = {
    'format': 'monad-zisk-aes-default-v1',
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
    'first_compact_submission_elapsed_seconds': report['proofs'][0]['elapsed_to_submission_seconds'],
    'cold_two_proof_process_wall_seconds': float(timing['elapsed_seconds']),
    'peak_rss_kib': int(timing['peak_rss_kib']),
    'new_verifier_accepts_both_encodings': True,
    'frozen_verifier_accepts_original_baseline': True,
    'conditional_ledger_threshold_preserved': True,
    'aes_accounting_scope': ledger['grinding']['scope'],
    'conditional_baseline_coefficient_bits': ledger['achieved_soundness_bits'],
    'honest_verifier_privacy_bits': ledger['achieved_honest_verifier_privacy_bits'],
    'rebuilt_blake3_profile_replays_baseline': True,
    'cross_profile_rejection_both_directions': True,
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
profiles = [read(f'profile-{i}.json') for i in range(2)]
for p in profiles:
    d = {e['name']:e for e in p['whir']['details']}
    assert d['hiding_fold_grinding']['calls'] == 4
    assert d['hiding_query_grinding']['calls'] == 4
summary['profile_seconds'] = {
    name: [next(e['nanoseconds'] / 1e9 for e in p['whir']['details'] if e['name'] == name) for p in profiles]
    for name in ('hiding_fold_grinding','hiding_query_grinding',
        'hiding_source_commit_encode','hiding_source_commit_merkle',
        'hiding_destination_encode','hiding_destination_merkle',
        'hiding_switch_mask_encode','hiding_switch_mask_merkle',
        'hiding_base_fresh_main_encode','hiding_base_fresh_main_merkle',
        'hiding_base_fresh_mask_encode','hiding_base_fresh_mask_merkle')
}
summary['mean_grinding_seconds'] = mean(summary['profile_seconds']['hiding_fold_grinding']) + mean(summary['profile_seconds']['hiding_query_grinding'])
summary['expected_submission_bytes'] = projection['bytes']['expected_compact_submission']
summary['actual_minus_expected_bytes'] = [n - summary['expected_submission_bytes'] for n in sizes]
summary['both_below_128_kib'] = all(n < 128 * 1024 for n in sizes)
summary['headroom_below_128_kib_bytes'] = [128 * 1024 - n for n in sizes]
summary['peak_rss_gib'] = summary['peak_rss_kib'] / 2**20
for wire in audit[:2]:
    bits=wire['pcs_categories_bits']
    fixed=sum(v for k,v in bits.items() if k not in {'opened_values','merkle_siblings','framing','padding'})/8
    assert fixed == projection['bytes']['fixed_protocol']
    assert bits['framing'] == projection['bytes']['codec_framing_bits']
assert report['outer_workspace_field_bytes'] == read('../grinding-margin/prove-report.json')['outer_workspace_field_bytes']
summary['pcs_workspace_bytes'] = report['pcs_workspace_bytes']
summary['previous_pcs_workspace_bytes'] = read('../grinding-margin/prove-report.json')['pcs_workspace_bytes']
summary['previous_mean_grinding_seconds'] = baseline['mean_grinding_seconds']
summary['observed_grinding_speedup'] = baseline['mean_grinding_seconds'] / summary['mean_grinding_seconds']
summary['grinding_sample_caveat'] = 'Different nonces and randomness; this ratio is not an equal-work kernel benchmark.'
(root/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
