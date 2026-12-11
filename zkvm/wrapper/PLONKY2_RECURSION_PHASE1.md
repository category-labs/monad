# Native-source recursion harness: local results

2026-12-04. The full five-proof chain works locally with all 68 public words
and synthetic extended-R1CS fixtures covering all seven source gate families.
Four runs passed fresh compact-only public verification. A 32,768-row leaf
shrinks to the same 4,096-row terminal circuit as the smaller leaves.

These fixtures test the native compiler, shared wires, public binding, recursion,
and serialization. They are not ZisK executions. Every statement seed has a
deterministically constructed satisfying witness; this is not an application
validity benchmark or a zero-knowledge/security proof.

## Measured proof sizes

All cases use a ZK leaf, two ordinary standard recursion layers, a rate-1/128
shrinking layer, and an ordinary Keccak terminal with rate 1/512, nine queries,
20 grinding bits, cap zero, and folds `[3,3]`. Only the final proof is transmitted.
The intermediate proof byte counts below are compact encodings for accounting;
the prover passes proof objects internally.

| Repetitions / statement seed | Source wires | Ordinary constraints | Custom applications | Leaf rows | Final compact bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 / 0 | 263 | 84 | 8 | 16,384 | 42,566 |
| 8 / 1 | 1,047 | 217 | 64 | 16,384 | 43,016 |
| 32 / 2 | 3,735 | 673 | 256 | 16,384 | 43,316 |
| 64 / 3 | 7,319 | 1,281 | 512 | 32,768 | 42,566 |

The smallest and largest native constraint graphs have 220 and 13,566 rows
before build-time padding and blinding, respectively. Source repetition counts
are not ZisK transaction counts. This is one proof per case, not a distribution
study or performance comparison.

For the 64-repetition case:

| Stage | Circuit rows | Compact bytes | Compact size bound |
| --- | ---: | ---: | ---: |
| ZK leaf | 32,768 | 142,359 | 149,068 |
| Standard recursion 1 | 8,192 | 123,407 | 127,968 |
| Standard recursion 2 | 4,096 | 119,648 | 122,336 |
| Rate-1/128 shrinking layer | 4,096 | 65,600 | 67,904 |
| Terminal | 4,096 | 42,566 | 43,766 |

Every final raw proof is 48,376 bytes. All final compact proofs have the same
fixed geometry; the measured differences come from authentication-path sharing.
Each stage's disjoint component counts equal its actual serializer length, and
every measured category satisfies the bound derived from its common circuit
data. The frontier formula also passed exhaustive tests on small capped trees.

These sizes include 544 bytes for the 68 public field words. They exclude a
separately transmitted application statement/envelope and the registered verifier
data (1,099 bytes per fixed terminal registration). A submission codec that
reconstructs those words is still pending.

## Implication for the 40 KB target

All four terminal circuits have 4,096 rows, 135 wires, 37 routed wires, six
constant columns, two challenges, quotient factor eight, and the same opening
lengths as the earlier toy screen. The full public interface therefore did not
invalidate that screen's circuit-geometry assumption in these runs.

The current stock compact bound is **43,766 bytes**. Reconstructing its 544
public-input bytes from the statement and adding the planned 269-byte envelope
would give **43,491 bytes**. That encoding is not implemented yet.

At the measured terminal geometry, changing to rate 1/2048, seven queries, and
24 grinding bits retains the calculated **37,359-byte complete bound** with
public-input reconstruction. This configuration has not been proved or emitted.
Its larger encoding domain and grinding work must fit the local resource budget.
The [recursion plan](RECURSION_PLAN.md) states the formula and assumptions.

## Validation and one integration fix

The release unit suite passed all 19 tests. It covers source-wire/public binding,
custom gate equations and selectors, fixed child keys, source-shape independence
from statement seed, serialization, and byte accounting. Formatting checks passed.

Each of the four final executions additionally checked:

- Raw and compact verification at every stage, and final encoding equivalence.
- Rejection of a change to each of the 68 terminal public words.
- Fresh-process verification with only the compact proof, verifier data, and
  statement. The trusted verifier digest is passed independently on the command
  line; it identifies the locally generated synthetic circuit.
- Controlled rejection of changed statement bytes, proof bytes, verifier digests,
  trailing bytes, and a noncanonical public-field encoding: 20 negative replays
  across four runs.

The first attempt produced and verified its full chain, but a corrupted
commitment changed Fiat-Shamir query indices and caused the pinned upstream
compressed verifier to panic on a missing map entry. The harness marked that
attempt failed and preserved it. The compact-input boundary now converts
unwinding panics into errors without retaining mutable verifier state. The
upstream panic hook may log the rejection. No upstream protocol change was made.
All four accepted runs use the rebuilt executable with this guard.

Privacy and soundness retain the obligations in the design plan. In particular,
the quadratic field, upstream conjectured FRI score, and approximately 95-bit
default Poseidon caveat do not establish 128-bit composed security. Passing these
tests establishes engineering correctness for the exercised cases.

## Preservation and reproduction

Private run root:
[recursion-phase1-2026-12-04](C:/Users/peter/Documents/zisk-wrapper-private/recursion-phase1-2026-12-04).
Successful cases are `reps01-seed00-v2`, `reps08-seed01-v2`,
`reps32-seed02-v2`, and `reps64-seed03-v2`. Each has a manifest checked by
read-back, generation and replay receipts, logs, proof files, public-only replay
files, and negative-test artifacts. `FAILED.json` overrides intermediate success
receipts in an unsuccessful attempt.

The final source archive is `source-bundle-03/sources.tar.gz`, containing 1,410
files in the original sibling-repository layout, including dirty source changes,
path dependencies, Cargo locks, native BLST sources, and scripts. Its SHA-256 is
`03689e6c3abefc96bee33e1e51daa831c3c55c822bdb1b06380cf5316c1d0e36`.
The preserved executable in `binary-v2` has SHA-256
`721c10c974b7eacd0e36f818703aa65603d1bb5e421e62df584ed43242cc0eff`.
Installed toolchains and registry dependencies are not vendored in that archive.
The environment receipt records the compiler, repository pins, and build flags.

Build with the recorded nightly compiler, `RUSTFLAGS=-C target-cpu=native`, and
the locked Cargo dependencies. For example, run a fresh case with:

```powershell
python -B zkvm/wrapper/tools/run_plonky2_synthetic.py `
  --bridge-exe 'C:/path/to/monad-zisk-plonky2-bridge.exe' `
  --out 'C:/Users/peter/Documents/zisk-wrapper-private/new-synthetic-run' `
  --repetitions 64 --statement-seed 3
```

Run one proof at a time. Prover randomness means proof bytes and compact
authentication lengths need not repeat. The common-data size bounds should.
Local preservation is complete for these runs; an off-machine backup is not
claimed. The frozen WHIR baseline and the paused large ZisK setup were unchanged.

Next: implement the statement-reconstructing submission codec, add a named
rate-11/seven-query terminal profile, and validate the proposed complete bound
with the actual serializer before attempting its proof.
