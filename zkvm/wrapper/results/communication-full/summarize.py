"""Summarize full compression runs and reconcile public verification and wire bytes."""
import json
from pathlib import Path
from statistics import mean

root = Path(__file__).resolve().parent
read = lambda name: json.loads((root / name).read_text())
report = read('prove-report.json')
receipts = [read('verify-and-test-0.json'), read('verify-1.json')]
audit = read('wire-audit.json')
baseline = json.loads((root.parent / 'first-message-full/summary.json').read_text())
sizes = []
for proof, receipt, wire in zip(report['proofs'], receipts, audit['proofs'], strict=True):
    assert receipt['verified'] and receipt['public_material_only']
    assert receipt['package_sha256'] == report['package_sha256'] == wire['package_sha256']
    assert receipt['ledger'] == report['ledger']
    assert proof['submission_bytes'] == receipt['submission_bytes'] == wire['submission_bytes']
    assert sum(wire['pcs_categories_bits'].values()) == 8*wire['pcs_bytes']
    assert wire['pcs_bytes'] + wire['outer_prefix_bytes'] + wire['submission_overhead_bytes'] == wire['submission_bytes']
    sizes.append(proof['submission_bytes'])
time_values = {}
for line in (root/'prove.time').read_text().splitlines():
    key, val = line.split('=',1)
    time_values[key] = float(val)
assert time_values['exit_status'] == 0
proving = [p['proving_seconds'] for p in report['proofs']]
summary = {
    'format': 'monad-zisk-communication-full-v1',
    'scope': 'Two sequential, single-core, internally profiled wrapper proofs; not benchmark medians. Underlying ZisK proof/witness supplied. New registration and verifier profile.',
    'submission_bytes': sizes,
    'submission_kib': [x/1024 for x in sizes],
    'mean_submission_bytes': mean(sizes),
    'size_reduction_percent_vs_previous_mean': 100*(1-mean(sizes)/mean(baseline['submission_bytes'])),
    'below_192_kib_ceiling': [x<=192*1024 for x in sizes],
    'ceiling_headroom_bytes': [192*1024-x for x in sizes],
    'objective_128_kib_gap_bytes': [x-128*1024 for x in sizes],
    'proving_seconds': proving,
    'mean_proving_seconds': mean(proving),
    'previous_mean_proving_seconds': baseline['mean_proving_seconds'],
    'proving_time_change_percent': 100*(mean(proving)/baseline['mean_proving_seconds']-1),
    'first_submission_elapsed_seconds': report['proofs'][0]['elapsed_to_submission_seconds'],
    'cold_two_proof_process_wall_seconds': time_values['elapsed_seconds'],
    'peak_rss_kib': int(time_values['peak_rss_kib']),
    'verify_seconds': [r['verify_seconds'] for r in receipts],
    'verified_in_separate_process': True,
    'public_only_verifier': True,
    'negative_checks': receipts[0]['negative_checks'],
    'cross_profile_rejection': {name:(root/name).read_text().strip() for name in ('cross-profile-old.log','cross-profile-new.log')},
    'package_sha256': report['package_sha256'],
    'achieved_soundness_bits': report['ledger']['achieved_soundness_bits'],
    'achieved_honest_verifier_privacy_bits': report['ledger']['achieved_honest_verifier_privacy_bits'],
    'stages': report['stages'],
}
(root/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
