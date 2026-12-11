#!/usr/bin/env python3
"""Exact linear identities for the PI correspondence proof; no proof generation.

The frequency-layer expressions are a manual transcription of the pinned
non-NEON Rust source. Symbolic coefficient equality proves an identity, rather
than sampling field inputs. This script is not a Rust semantic verifier.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re

DOCS = Path(__file__).resolve().parents[1]
WIDTH = 12
MAX_LIMB = (1 << 32) - 1
MAX_INTERMEDIATE = 0


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Linear:
    coeffs: tuple

    def __post_init__(self):
        global MAX_INTERMEDIATE
        require(len(self.coeffs) == WIDTH, 'linear dimension')
        bound = sum(abs(c) for c in self.coeffs) * MAX_LIMB
        MAX_INTERMEDIATE = max(MAX_INTERMEDIATE, bound)
        require(bound < 1 << 63, 'signed intermediate fits i64')

    def __add__(self, rhs):
        return Linear(tuple(a + b for a, b in zip(self.coeffs, rhs.coeffs)))

    def __neg__(self):
        return Linear(tuple(-a for a in self.coeffs))

    def __sub__(self, rhs):
        return self + (-rhs)

    def __mul__(self, scalar):
        require(isinstance(scalar, int), 'only constant multiplication is linear')
        return Linear(tuple(a * scalar for a in self.coeffs))


def fft4(x):
    z0, z2 = x[0] + x[2], x[0] - x[2]
    z1, z3 = x[1] + x[3], x[1] - x[3]
    return z0 + z1, (z2, -z3), z0 - z1


def block1(x, y):
    x0, x1, x2 = x
    y0, y1, y2 = y
    return (x0*y0+x1*y2+x2*y1, x0*y1+x1*y0+x2*y2, x0*y2+x1*y1+x2*y0)


def block2(x, y):
    (x0r, x0i), (x1r, x1i), (x2r, x2i) = x
    (y0r, y0i), (y1r, y1i), (y2r, y2i) = y
    x0s, x1s, x2s = x0r+x0i, x1r+x1i, x2r+x2i
    y0s, y1s, y2s = y0r+y0i, y1r+y1i, y2r+y2i
    m0 = x0r*y0r, x0i*y0i
    m1 = x1r*y2r, x1i*y2i
    m2 = x2r*y1r, x2i*y1i
    z0r = (m0[0]-m0[1])+(x1s*y2s-m1[0]-m1[1])+(x2s*y1s-m2[0]-m2[1])
    z0i = (x0s*y0s-m0[0]-m0[1])+(-m1[0]+m1[1])+(-m2[0]+m2[1])
    m0 = x0r*y1r, x0i*y1i
    m1 = x1r*y0r, x1i*y0i
    m2 = x2r*y2r, x2i*y2i
    z1r = (m0[0]-m0[1])+(m1[0]-m1[1])+(x2s*y2s-m2[0]-m2[1])
    z1i = (x0s*y1s-m0[0]-m0[1])+(x1s*y0s-m1[0]-m1[1])+(-m2[0]+m2[1])
    m0 = x0r*y2r, x0i*y2i
    m1 = x1r*y1r, x1i*y1i
    m2 = x2r*y0r, x2i*y0i
    z2r = (m0[0]-m0[1])+(m1[0]-m1[1])+(m2[0]-m2[1])
    z2i = (x0s*y2s-m0[0]-m0[1])+(x1s*y1s-m1[0]-m1[1])+(x2s*y0s-m2[0]-m2[1])
    return (z0r, z0i), (z1r, z1i), (z2r, z2i)


def block3(x, y):
    x0, x1, x2 = x
    y0, y1, y2 = y
    return (x0*y0-x1*y2-x2*y1, x0*y1+x1*y0-x2*y2, x0*y2+x1*y1+x2*y0)


def ifft4(y):
    z0, z1 = y[0]+y[2], y[0]-y[2]
    z2, z3 = y[1][0], -y[1][1]
    out = z0+z2, z1+z3, z0-z2, z1-z3
    for value in out:
        require(all(c >= 0 for c in value.coeffs), 'nonnegative value at u64 cast')
    return out


def constant_array(source, name):
    # Only flat literal arrays are accepted. Array types may contain constants.
    match = re.search(r'const\s+' + re.escape(name) + r'\s*:[^=]*=\s*\[([^\]]*)\]', source)
    require(match is not None, 'missing literal array ' + name)
    body = match.group(1)
    require(re.fullmatch(r'[\s,0-9a-fx_\-]*', body) is not None, 'nonliteral array ' + name)
    return [int(token.strip().replace('_', ''), 0) for token in body.split(',') if token.strip()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), 'use a fresh output path')
    manifest = json.loads((DOCS/'results/plonky2-foundation-v1-source.json').read_text())
    for name, expected in manifest['source_files'].items():
        data = (args.source_root/name).read_bytes()
        require(len(data) == expected['bytes'] and sha256(data).hexdigest() == expected['sha256'],
                'pinned source mismatch: ' + name)
    path = args.source_root/'plonky2/src/hash/poseidon_goldilocks.rs'
    source = path.read_text(encoding='utf-8')
    circ = constant_array(source, 'MDS_MATRIX_CIRC')
    diag = constant_array(source, 'MDS_MATRIX_DIAG')
    partial = constant_array(source, 'FAST_PARTIAL_ROUND_CONSTANTS')
    require(len(circ) == len(diag) == WIDTH, 'matrix width')
    require(diag == [8] + [0]*11, 'only first diagonal term is nonzero')
    require(len(partial) == 22 and partial[-1] == 0, 'last partial constant omitted by gate is zero')
    require(constant_array(source, 'MDS_FREQ_BLOCK_ONE') == [16, 32, 16], 'block1 constants')
    require(constant_array(source, 'MDS_FREQ_BLOCK_THREE') == [-1, -8, 2], 'block3 constants')
    require('[(2, -1), (-4, 1), (16, 1)]' in source, 'block2 constants')
    inputs = [Linear(tuple(int(i == j) for j in range(WIDTH))) for i in range(WIDTH)]
    u = [fft4(inputs[offset::3]) for offset in range(3)]
    v0 = block1([v[0] for v in u], [16, 32, 16])
    v1 = block2([v[1] for v in u], [(2, -1), (-4, 1), (16, 1)])
    v2 = block3([v[2] for v in u], [-1, -8, 2])
    outputs = [None]*WIDTH
    for offset in range(3):
        values = ifft4((v0[offset], v1[offset], v2[offset]))
        for j, value in enumerate(values):
            outputs[offset+3*j] = value
    matrix = [list(value.coeffs) for value in outputs]
    expected = [[circ[(column-row) % WIDTH] for column in range(WIDTH)] for row in range(WIDTH)]
    require(matrix == expected, 'all 144 coefficients equal the native/gate circulant matrix')
    recombined_bound = max(sum(row) for row in matrix)*((1 << 64)-1)
    diagonal_bound = 8*((1 << 64)-1)
    require(recombined_bound < 1 << 96 and diagonal_bound < 1 << 96, 'u96 reductions lose no high bits')
    # This calculation checks the saved instance of the general decoder lemma.
    # The universal argument is in the accompanying proof, not this arithmetic.
    N, A, e = 16777216, 420148, 8245
    gap = A*A-N*e
    mu_sufficient = N*e//gap+1
    mu_saved = 8
    require(mu_saved >= mu_sufficient, 'frozen decoder choice satisfies sufficient bound')
    D = mu_saved*A-1
    ell = D//e
    variables = sum(mu_saved*A-e*j for j in range(ell+1))
    constraints = N*mu_saved*(mu_saved+1)//2
    require(variables > constraints, 'saved dimensions')
    report = {
        'status': 'Exact PI linear identities and saved decoder inequality checked',
        'scope': 'Manual source correspondence plus exact symbolic coefficient arithmetic; not whole-program verification or a hash-security bound',
        'source_files_matched': len(manifest['source_files']),
        'source_manifest_sha256': sha256((DOCS/'results/plonky2-foundation-v1-source.json').read_bytes()).hexdigest(),
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'mds': {'circulant_matrix': matrix, 'coefficient_equalities': WIDTH*WIDTH,
                'max_signed_intermediate_absolute_bound': MAX_INTERMEDIATE,
                'recombined_u96_bound': recombined_bound, 'diagonal_u96_bound': diagonal_bound},
        'last_partial_round_constant': partial[-1],
        'gate_constraint_count': 1+4+3*12+22+4*12+12,
        'decoder_worked_case': {'sufficient_mu': mu_sufficient, 'saved_mu': mu_saved,
                               'variables': variables, 'constraints': constraints},
        'not_established': ['concrete Poseidon collision advantage', 'complete registration correspondence',
                            'ZisK compiler projection', 'ARM NEON native hash correspondence'],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: report[k] for k in ('status', 'source_files_matched', 'decoder_worked_case')}))


if __name__ == '__main__':
    main()
