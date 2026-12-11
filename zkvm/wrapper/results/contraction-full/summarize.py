"""Validate exported records and derive the full-proof timing comparison."""
import hashlib
import json
from pathlib import Path
from statistics import mean

root = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def timing(path):
    return dict(line.split('=', 1) for line in path.read_text().splitlines())


for line in (root / 'report-files.sha256').read_text().splitlines():
    digest, name = line.split('  ', 1)
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest, name

report = read(root / 'prove-report.json')
old = read(root.parent / 'phase3/prove-report.json')
profiled = read(root.parent / 'profile/prove-report.json')
profiles = [read(root / f'profile-{i}.json') for i in range(2)]
baseline_profiles = [read(root.parent / f'profile/profile-{i}.json') for i in range(2)]
verified = [read(root / name) for name in ('verify-and-test-0.json', 'verify-1.json')]
assert all(v['verified'] and v['public_material_only'] for v in verified)
assert verified[0]['negative_checks'] == read(root.parent / 'profile/verify-and-test-0.json')['negative_checks']
assert report['fresh_witness_and_mask_roots']
assert (root / 'ledger.json').read_bytes() == (root.parent / 'profile/ledger.json').read_bytes()
assert report['ledger'] == old['ledger'] == profiled['ledger']

sections = {}
for category in ('phases', 'details'):
    current = [{e['name']: e for e in p['hyperplonk'][category]} for p in profiles]
    prior = [{e['name']: e for e in p['hyperplonk'][category]} for p in baseline_profiles]
    sections[category] = [{
        'name': name,
        'seconds': [p[name]['nanoseconds'] / 1e9 for p in current],
        'mean_seconds': mean(p[name]['nanoseconds'] / 1e9 for p in current),
        'baseline_mean_seconds': mean(p[name]['nanoseconds'] / 1e9 for p in prior),
        'calls': [p[name]['calls'] for p in current],
    } for name in current[0]]
details = {e['name']: e for e in sections['details']}
for name in ('mulperm_second_group_round_1_precompute', 'mulperm_second_group_round_1_cells'):
    assert details[name]['calls'] == [1, 1]
prove_seconds = [p['proving_seconds'] for p in report['proofs']]
old_mean = mean(p['proving_seconds'] for p in old['proofs'])
profiled_mean = mean(p['proving_seconds'] for p in profiled['proofs'])
new_mean = mean(prove_seconds)
wall = timing(root / 'prove.time')
assert wall['exit_status'] == '0'
summary = {
    'format': 'monad-zisk-contraction-full-summary-v1',
    'scope': 'Two sequential proofs, one core, internal profiling enabled; not benchmark medians. Existing ZisK proof/witness supplied; no source ZisK proving time included.',
    'proving_seconds': prove_seconds,
    'mean_proving_seconds': new_mean,
    'baseline_uninstrumented_mean_seconds': old_mean,
    'speedup_vs_uninstrumented': old_mean / new_mean,
    'reduction_percent_vs_uninstrumented': 100 * (1 - new_mean / old_mean),
    'baseline_instrumented_mean_seconds': profiled_mean,
    'speedup_vs_instrumented': profiled_mean / new_mean,
    'first_submission_elapsed_seconds': report['proofs'][0]['elapsed_to_submission_seconds'],
    'cold_two_proof_process_wall_seconds': float(wall['elapsed_seconds']),
    'peak_rss_kib': int(wall['peak_rss_kib']),
    'verify_seconds': [v['verify_seconds'] for v in verified],
    'normal_cold_verifier_wall_seconds': float(timing(root / 'verify-1.time')['elapsed_seconds']),
    'first_submission_plus_separate_cold_verifier_seconds': report['proofs'][0]['elapsed_to_submission_seconds'] + float(timing(root / 'verify-1.time')['elapsed_seconds']),
    'submission_bytes': [p['submission_bytes'] for p in report['proofs']],
    'stages': report['stages'],
    'ledger_unchanged': True,
    'existing_verifier_accepted': 2,
    'negative_checks': verified[0]['negative_checks'],
    'accounting': 'Phases are disjoint; details nest and overlap phases. Do not sum categories. First-submission plus verifier is a sum of separately measured intervals, not one orchestration timer.',
    'sections': sections,
}
(root / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: v for k, v in summary.items() if k != 'sections'}, indent=2))
