"""Count the current pinned Goldilocks wrapper's wire fields; emit no values.

This is an independent size auditor, not a cryptographic verifier. Inputs must
be submissions already accepted by the existing verifier. Codec reference:
hypercat/src/pcs/whir/zk/codec.rs::write_opening (LSB-first bit stream).
"""
import hashlib
import json
import sys
from collections import defaultdict
from pathlib import Path

OUTER_BYTES = 10024
OVERHEAD = 269


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0
        self.bits = defaultdict(int)
        self.layers = []

    def take(self, count, category):
        assert 0 <= count <= len(self.data) * 8 - self.pos
        self.bits[category] += count
        self.pos += count

    def integer(self, count, category='framing'):
        offset = self.pos % 8
        first = self.pos // 8
        value = int.from_bytes(self.data[first:(self.pos + count + 7) // 8], 'little')
        self.take(count, category)
        return (value >> offset) & ((1 << count) - 1)

    def count(self):
        count = self.integer(32)
        assert count <= len(self.data)
        return count

    def nonce(self):
        if self.integer(1):
            self.take(64, 'grinding_nonces')

    def vector(self, category, width=128):
        count = self.count()
        self.take(count * width, category)
        return count

    def layer(self, name, typed=False):
        width = (128 if self.integer(1) else 64) if typed else 128
        values = self.vector('opened_values', width)
        siblings = self.vector('merkle_siblings', 256)
        self.layers.append({'name': name, 'field_bits': width, 'values': values,
                            'value_bytes': values * width // 8,
                            'siblings': siblings, 'sibling_bytes': siblings * 32})


def audit(path):
    data = path.read_bytes()
    assert data[:8] == b'MZKWP001'
    assert int.from_bytes(data[40:48], 'little') == len(data) - OVERHEAD
    assert int.from_bytes(data[48:52], 'little') == 209
    assert data[52:60] == bytes(8)
    pcs = data[OVERHEAD + OUTER_BYTES:]
    assert pcs[:4] in (b'HZWG', b'HZW2')
    assert data[OVERHEAD:OVERHEAD+4] == (b'HZG2' if pcs[:4] == b'HZW2' else b'HZG1')
    r = Reader(pcs)
    r.take(32, 'framing')
    sumchecks = []
    for i in range(r.count()):
        r.take(256, 'commitment_roots')
        r.take(128, 'sumcheck_targets')
        sumchecks.append(r.vector('sumcheck_wires'))
        r.nonce()
    rounds = []
    for i in range(r.count()):
        joint = r.integer(1)
        r.take(256 * (1 if joint else 2), 'commitment_roots')
        answers = r.vector('ood_answers')
        r.nonce()
        openings = r.count()
        rounds.append({'joint_commitment': bool(joint), 'ood_answers': answers,
                       'source_openings': openings})
        for j in range(openings):
            r.layer(f'switch_{i}/source_{j}', typed=True)
    r.take(256, 'commitment_roots')
    fresh_roots = r.count()
    r.take(fresh_roots * 256, 'commitment_roots')
    r.take(128, 'base_claim')
    revealed = {'main_message': r.vector('revealed_main_message'),
                'main_randomness': r.vector('revealed_main_randomness'), 'masks': []}
    for i in range(r.count()):
        revealed['masks'].append({'message': r.vector('revealed_mask_messages'),
                                  'randomness': r.vector('revealed_mask_randomness')})
    r.nonce()
    for j in range(r.count()):
        r.layer(f'base/source_{j}', typed=True)
    r.layer('base/fresh_main')
    for j in range(r.count()):
        r.layer(f'base/mask_{j}/carried')
        r.layer(f'base/mask_{j}/fresh')
    padding = len(pcs) * 8 - r.pos
    assert 0 <= padding < 8
    assert r.integer(padding, 'padding') == 0
    assert sum(r.bits.values()) == len(pcs) * 8
    return {'wire_format': pcs[:4].decode(), 'submission_bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'package_sha256': data[8:40].hex(),
            'outer_prefix_bytes': OUTER_BYTES, 'submission_overhead_bytes': OVERHEAD,
            'pcs_bytes': len(pcs), 'pcs_categories_bits': dict(r.bits),
            'pcs_categories_bytes': {k: v / 8 for k, v in r.bits.items()},
            'sumcheck_wire_counts': sumchecks, 'rounds': rounds,
            'revealed_field_counts': revealed, 'openings': r.layers,
            'exact_total_reconciled': True}


if __name__ == '__main__':
    print(json.dumps({'format': 'monad-zisk-wire-audit-v1',
                      'proofs': [audit(Path(arg)) for arg in sys.argv[1:]]}, indent=2))
