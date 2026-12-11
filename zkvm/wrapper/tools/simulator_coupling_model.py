"""Finite-field coupling checks, not a backend proof or a security experiment.

The first polynomial is nonlinear in private oracle masks. Its Boolean sum is
zero. We choose public wires first, recover a compatible mask pool separately
for several witnesses, and check all five delayed claims with one batch.
The second polynomial is public, so its zero-mask transcript is deterministic.
"""
import hashlib
import itertools
import json
import random
from collections import Counter

P = 101
D = 5


def inv(x):
    return pow(x % P, -1, P)


def evaluate(a, x):
    value = 0
    for coefficient in reversed(a):
        value = (value * x + coefficient) % P
    return value


def solve(rows, rhs, variables, random_source):
    """Uniform affine-space solution via elimination and uniform free variables."""
    matrix = [[x % P for x in row] + [b % P] for row, b in zip(rows, rhs)]
    pivots = []
    active = 0
    for column in range(variables):
        pivot = next((r for r in range(active, len(matrix)) if matrix[r][column]), None)
        if pivot is None:
            continue
        matrix[active], matrix[pivot] = matrix[pivot], matrix[active]
        scale = inv(matrix[active][column])
        matrix[active] = [(x * scale) % P for x in matrix[active]]
        for r in range(len(matrix)):
            if r == active:
                continue
            scale = matrix[r][column]
            matrix[r] = [(x - scale * y) % P for x, y in zip(matrix[r], matrix[active])]
        pivots.append(column)
        active += 1
        if active == len(matrix):
            break
    assert all(any(row[:variables]) or row[-1] == 0 for row in matrix)
    answer = [random_source.randrange(P) for _ in range(variables)]
    free = set(range(variables)) - set(pivots)
    for r, column in enumerate(pivots):
        answer[column] = (matrix[r][-1] - sum(matrix[r][j] * answer[j] for j in free)) % P
    assert all(sum(a * b for a, b in zip(row, answer)) % P == value % P for row, value in zip(rows, rhs))
    return answer, len(pivots)


def interpolate(values):
    n = len(values)
    return solve([[pow(x, h, P) for h in range(n)] for x in range(n)], values, n, random.Random(0))[0]


def challenge(label, history):
    encoded = json.dumps([label, history], separators=(",", ":")).encode()
    return int.from_bytes(hashlib.sha256(encoded).digest(), "little") % P


def eqbit(a, b):
    return (1 - a - b + 2 * a * b) % P


def wire_coefficients(wire, claim):
    result = [wire[0], 0] + wire[1:]
    result[1] = (claim - 2 * result[0] - sum(result[2:])) % P
    return result


def mask_observations(masks, r0):
    z0, z1 = masks[:D + 1], masks[D + 1:]
    endpoint0 = (evaluate(z0, 0) + evaluate(z0, 1)) % P
    endpoint1 = (evaluate(z1, 0) + evaluate(z1, 1)) % P
    first = [(2 * x) % P for x in z0]
    first[0] = (first[0] + endpoint1) % P
    second = list(z1)
    second[0] = (second[0] + evaluate(z0, r0)) % P
    return [(2 * (endpoint0 + endpoint1)) % P] + [first[0]] + first[2:] + [second[0]] + second[2:]


def first_phase(seed):
    rng = random.Random(seed)
    theta = [11, 23]
    target = rng.randrange(P)
    history = [theta, target]
    epsilon = challenge("epsilon", history)
    running = target
    wires, point = [], []
    for j in range(2):
        wire = [rng.randrange(P) for _ in range(D)]
        history.append(wire)
        r = challenge(f"round-{j}", history)
        history.append(r)
        running = evaluate(wire_coefficients(wire, running), r)
        wires.append(wire)
        point.append(r)
    if point[0] in (0, 1):
        return None
    y = [rng.randrange(P) for _ in range(3)]
    public_terminal = eqbit(theta[0], point[0]) * eqbit(theta[1], point[1]) * (y[0] * y[1] - 1) % P
    anchor = (running - epsilon * public_terminal) % P
    weights = [challenge(f"batch-{j}", history + [y, anchor]) for j in range(4)]
    u, v, b, c = weights
    joint = (u * anchor + y[0] + b * y[1] + c * y[2]) % P
    observations = [target] + wires[0] + wires[1]
    columns = []
    for j in range(2 * (D + 1)):
        unit = [0] * (2 * (D + 1))
        unit[j] = 1
        columns.append(mask_observations(unit, point[0]))
    matrix = [list(row) for row in zip(*columns)]
    instances = []
    for witness in ([3, inv(3), 10], [5, inv(5), 19], [9, inv(9), 55]):
        h = point[0] * (1 - point[0]) % P
        oracle_masks = [(yi - fi) * inv(h) % P for yi, fi in zip(y, witness)]

        def main(x0, x1):
            hx = x0 * (1 - x0) % P
            g0 = (witness[0] + oracle_masks[0] * hx) % P
            g1 = (witness[1] + oracle_masks[1] * hx) % P
            return eqbit(theta[0], x0) * eqbit(theta[1], x1) * (g0 * g1 - 1) % P

        assert sum(main(x0, x1) for x0, x1 in itertools.product((0, 1), repeat=2)) % P == 0
        p0 = interpolate([(main(x, 0) + main(x, 1)) % P for x in range(D + 1)])
        p1 = interpolate([main(point[0], x) for x in range(D + 1)])
        plain = [0, p0[0]] + p0[2:] + [p1[0]] + p1[2:]
        rhs = [(a - epsilon * b) % P for a, b in zip(observations, plain)]
        masks, rank = solve(matrix, rhs, 2 * (D + 1), random.Random(seed + 800))
        assert rank == 2 * D + 1
        terminal_mask = (evaluate(masks[:D + 1], point[0]) + evaluate(masks[D + 1:], point[1])) % P
        assert terminal_mask == anchor
        assert all((fi + h * ci) % P == yi for fi, ci, yi in zip(witness, oracle_masks, y))
        pool = masks + oracle_masks
        covector = [u * pow(point[0], j, P) % P for j in range(D + 1)]
        covector += [u * pow(point[1], j, P) % P for j in range(D + 1)]
        covector += [h, b * h % P, c * h % P]
        batched_source = (witness[0] + b * witness[1] + c * witness[2]) % P
        assert (batched_source + sum(a * b for a, b in zip(covector, pool))) % P == joint
        instances.append([batched_source] + pool)
    # Same public terminal Z and d for every coupled private pool, even though
    # its first anchor depends nonlinearly on the oracle-masked witness values.
    ell = [1] + covector
    fresh_claim = rng.randrange(P)
    gamma = challenge("gamma", history + [y, anchor, fresh_claim])
    z, rank = solve([ell], [(fresh_claim + gamma * joint) % P], len(ell), rng)
    assert rank == 1
    for latent in instances:
        pad = [(zi - gamma * vi) % P for zi, vi in zip(z, latent)]
        assert sum(a * b for a, b in zip(ell, pad)) % P == fresh_claim
    return z


def adaptive_seed_check(z, seed):
    rng = random.Random(seed)
    # These rows depend on a public compression of Z and its new transcript.
    folded = sum((j + 1) * value for j, value in enumerate(z)) % P
    x0 = 1 + challenge("new-row-0", [folded]) % (P - 1)
    x1 = 1 + challenge("new-row-1", [folded, x0]) % (P - 1)
    if x1 == x0:
        x1 = x1 % (P - 1) + 1
    rows = [x0, x1]
    seeds = [rng.randrange(P) for _ in range(4)]  # q+2
    qpoly = [x0 * x1 % P, -(x0 + x1) % P, 1]
    for gamma in (0, 1, 37):
        zseeds = [rng.randrange(P) for _ in seeds]
        original = [evaluate(seeds, x) for x in rows]
        fresh = [(evaluate(zseeds, x) - gamma * value) % P for x, value in zip(rows, original)]
        changed = [(a + (qpoly[j] if j < len(qpoly) else 0)) % P for j, a in enumerate(seeds)]
        assert [evaluate(changed, x) for x in rows] == original
        assert [(evaluate(zseeds, x) - gamma * evaluate(changed, x)) % P for x in rows] == fresh
    hidden = next(x for x in range(1, P) if x not in rows)
    assert evaluate(qpoly, hidden) != 0
    assert len({(evaluate(seeds, hidden) + delta * evaluate(qpoly, hidden)) % P for delta in range(P)}) == P


def adaptive_preimage_count():
    """Exhaust all tapes of a two-round nonlinear main over the tiny field F5."""
    p = 5
    joint = Counter()
    for c in range(p):
        counts = Counter()
        for tape in itertools.product(range(p), repeat=6):
            a0, a1, a2, b0, b1, b2 = tape
            target = 2 * (2 * a0 + a1 + a2 + 2 * b0 + b1 + b2) % p
            epsilon = (target * target + 3) % p
            # p_c(X,Y)=c^2 X(1-X)(1+Y) has Boolean sum zero.
            wire0 = ((2 * a0 + 2 * b0 + b1 + b2) % p,
                     (2 * a2 - 3 * epsilon * c * c) % p)
            r0 = (target + 2 * wire0[0] + 3 * wire0[1]) % p
            z0r = (a0 + a1 * r0 + a2 * r0 * r0) % p
            main0 = c * c * r0 * (1 - r0) % p
            wire1 = ((b0 + z0r + epsilon * main0) % p, b2)
            t = (target,) + wire0 + wire1
            counts[t] += 1
            h = r0 * (1 - r0) % p
            if h:
                joint[(t, (2 + h * c) % p)] += 1
        # Every complete adaptive field transcript has p^(m-1)=5 preimages.
        assert len(counts) == p ** 5
        assert set(counts.values()) == {p}
    # A terminal y selects one c, so its joint preimage count is unchanged.
    assert len(joint) == (p ** 5 * (p - 2) // p) * p
    assert set(joint.values()) == {p}
    return {"prime": p, "oracle_masks": p, "tapes_per_mask": p ** 6,
            "transcripts_per_mask": p ** 5, "preimages_per_transcript": p,
            "nonaborting_transcript_y_pairs": len(joint)}


def switch_joint_translation():
    """The R and OOD-pad terms cancel jointly; dynamic RS seeds hide the change."""
    rows, ood = (3, 7), (11, 13)
    delta_r = [rows[0] * rows[1] % P, -(rows[0] + rows[1]) % P, 1, 0]
    # Pad coefficients follow the folded seed prefix in the actual polynomial.
    seed_count = len(delta_r)
    pad = solve([[1, x] for x in ood],
                [-evaluate(delta_r, x) * inv(pow(x, seed_count, P)) % P for x in ood],
                2, random.Random(0))[0]
    assert all((evaluate(delta_r, x) + pow(x, seed_count, P) * evaluate(pad, x)) % P == 0 for x in ood)
    assert all(evaluate(delta_r, x) == 0 for x in rows)
    weights_ood, weights_query, main_degree = (17, 19), (23, 29), 9
    auxiliary_delta = sum(w * pow(x, main_degree, P) *
                          (evaluate(delta_r, x) + pow(x, seed_count, P) * evaluate(pad, x))
                          for w, x in zip(weights_ood, ood))
    auxiliary_delta += sum(w * pow(x, main_degree, P) * evaluate(delta_r, x)
                           for w, x in zip(weights_query, rows))
    assert auxiliary_delta % P == 0
    assert sum(w * pow(x, main_degree, P) * evaluate(delta_r, x)
               for w, x in zip(weights_ood, ood)) % P != 0
    delta_message = delta_r + pad
    m = len(delta_message)
    delta_seeds = solve([[pow(x, j, P) for j in range(4)] for x in rows],
                        [-evaluate(delta_message, x) * inv(pow(x, m, P)) % P
                         for x in rows], 4, random.Random(1))[0]
    assert all((evaluate(delta_message, x) + pow(x, m, P) *
                evaluate(delta_seeds, x)) % P == 0 for x in rows)


def main():
    fiber_counts = adaptive_preimage_count()
    switch_joint_translation()
    count = 0
    for seed in range(100):
        z = first_phase(seed)
        if z is not None:
            adaptive_seed_check(z, seed)
            count += 1
    print(json.dumps({
        "scope": "finite-field algebraic coupling regression, not backend or security evidence",
        "prime": P, "nonaborting_transcripts": count, "witnesses_per_transcript": 3,
        "adaptive_fiber_enumeration": fiber_counts,
        "checks": ["nonlinear first-main polynomial", "one compatible pool for all five claims",
                   "four-coin joint claim", "common terminal Z and fresh claim",
                   "query rows chosen after public Z compression", "seed translations at gamma=0,1,37",
                   "joint OOD/source-seed cancellation and dynamic-row preservation"],
    }, indent=2))


if __name__ == "__main__":
    main()
