"""Check paired encodings without printing proof values; not a verifier."""
import json
import sys
from pathlib import Path
import audit_wire


class PairReader(audit_wire.Reader):
    instances = []

    def __init__(self, data):
        super().__init__(data)
        self.payloads = {}
        self.common_prefix = None
        self.instances.append(self)

    def layer(self, name, typed=False):
        if name == 'base/fresh_main':
            # Everything before this field agrees except the four-byte magic.
            self.common_prefix = (self.pos - 32,
                int.from_bytes(self.data[4:(self.pos + 7) // 8], 'little')
                & ((1 << (self.pos - 32)) - 1))
        width = (128 if self.integer(1) else 64) if typed else 128
        values = [self.integer(width, 'opened_values') for _ in range(self.count())]
        siblings = [self.integer(256, 'merkle_siblings') for _ in range(self.count())]
        self.payloads[name] = (width, values, siblings)
        self.layers.append(dict(name=name, field_bits=width, values=len(values),
                                value_bytes=len(values) * width // 8,
                                siblings=len(siblings), sibling_bytes=len(siblings)*32))


def compare(compact_path, full_path):
    PairReader.instances.clear()
    compact = audit_wire.audit(compact_path)
    full = audit_wire.audit(full_path)
    c, f = PairReader.instances
    assert compact['wire_format'] == 'HZW2' and full['wire_format'] == 'HZWG'
    cb, fb = compact_path.read_bytes(), full_path.read_bytes()
    assert cb[:40] == fb[:40] and cb[48:269] == fb[48:269]
    assert cb[273:269+audit_wire.OUTER_BYTES] == fb[273:269+audit_wire.OUTER_BYTES]
    assert c.common_prefix == f.common_prefix
    assert list(c.payloads) == list(f.payloads)
    removed = 0
    for name, (width, values, siblings) in c.payloads.items():
        full_width, full_values, full_siblings = f.payloads[name]
        assert width == full_width and siblings == full_siblings, name
        if name == 'base/fresh_main':
            remaining = iter(full_values)
            assert all(any(v == wanted for v in remaining) for wanted in values)
        elif name.startswith('base/mask_') and name.endswith('/fresh'):
            assert values == [], name
        else:
            assert values == full_values, name
        removed += (len(full_values) - len(values)) * width // 8
    assert full['submission_bytes'] - compact['submission_bytes'] == removed
    return dict(compact_sha256=compact['sha256'], full_sha256=full['sha256'],
                same_outer_statement_and_proof=True,
                unchanged_nonfresh_pcs_fields_and_all_siblings=True,
                fresh_main_collateral_is_subsequence=True,
                all_fresh_mask_values_omitted=True, exact_bytes_removed=removed)


if __name__ == '__main__':
    audit_wire.Reader = PairReader
    paths = [Path(p) for p in sys.argv[1:]]
    assert len(paths) == 4
    print(json.dumps({'scope': 'Structural comparison only; transcript-derived omission positions and authenticity are checked by cryptographic verification.',
                      'pairs': [compare(paths[0], paths[2]), compare(paths[1], paths[3])]}, indent=2))
