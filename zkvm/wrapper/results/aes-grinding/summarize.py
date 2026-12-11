"""Check equal-work streams and summarize serialized primitive benchmarks."""
import json
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent


def read(name):
    return [json.loads(line) for line in (ROOT / name).read_text().splitlines()]


rows = {name: read(name + '-controlled.jsonl')
        for name in ('blake3', 'aesni8', 'vaes256', 'vaes512')}
for name, samples in rows.items():
    assert len(samples) == 7
    assert [r['sample'] for r in samples] == list(range(7))
    assert all(r['candidates'] == 2**24 for r in samples)
for name in ('vaes256', 'vaes512'):
    assert [(r['checksum'], r['hits']) for r in rows[name]] == [
        (r['checksum'], r['hits']) for r in rows['aesni8']]
after = read('blake3-control-after.jsonl')
assert [(r['checksum'], r['hits']) for r in after] == [
    (r['checksum'], r['hits']) for r in rows['blake3']]
base = median(r['ns_per_candidate'] for r in rows['blake3'])
result = {
    'scope': 'Single-core, sequential primitive benchmark. No full AES wrapper proof.',
    'controlled_candidates_per_sample': 2**24,
    'samples_per_backend': 7,
    'aes_backends_match_each_other': True,
    'blake3_control_stream_unchanged': True,
    'controlled': {},
    'searches': {},
}
expected_trials = 4 * 2**24 + 4 * 2**26
for name, samples in rows.items():
    ns = median(r['ns_per_candidate'] for r in samples)
    result['controlled'][name] = {
        'median_ns_per_candidate': ns,
        'million_candidates_per_second': 1000/ns,
        'speedup_over_blake3': base/ns,
        'min_ns_per_candidate': min(r['ns_per_candidate'] for r in samples),
        'max_ns_per_candidate': max(r['ns_per_candidate'] for r in samples),
        'projected_seconds_for_335544320_candidates': ns * expected_trials / 1e9,
    }
after_ns = median(r['ns_per_candidate'] for r in after)
result['blake3_after_median_ns_per_candidate'] = after_ns
result['blake3_control_drift_percent'] = 100 * (after_ns / base - 1)
for name in ('blake3', 'vaes512'):
    events = read(name + '-search.jsonl')
    assert [r['event'] for r in events] == list(range(8))
    assert [r['bits'] for r in events] == [24]*4 + [26]*4
    assert all(r['verified'] for r in events)
    assert all(r['candidates_evaluated'] == (r['nonce']//128+1)*128 for r in events)
    ns = sum(r['nanoseconds'] for r in events)
    trials = sum(r['candidates_evaluated'] for r in events)
    result['searches'][name] = {
        'seconds': ns/1e9, 'candidates_evaluated': trials,
        'aggregate_ns_per_candidate': ns/trials, 'all_verified': True,
        'nonces': [r['nonce'] for r in events],
    }
setup = read('key-setup.jsonl')[0]
result['aes256_key_expansion_ns_per_key'] = setup['nanoseconds']/setup['keys']
(ROOT/'summary.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result, indent=2))
