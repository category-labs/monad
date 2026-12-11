# Resume checkpoint: affine recursion and finite security bounds

Paused at the user's request on 2026-12-08. No proof, build, geometry run, or
remote job is left running. The goal is unfinished. The frozen full-application
baseline is still 36,759 bytes; its masking is not security-certified.

The implemented affine backend has a separate, verified synthetic six-proof
chain. Its terminal payload is 41,937 bytes at reduced security parameters.
The saved proofs replay from a clean offline restore. That checkpoint remains
unchanged. This iteration added a geometry example and arithmetic analysis;
it changed no prover or verifier implementation.

## What the geometry checks established

The new example skips fixed-column commitments and substitutes distinct child
key constants. Its measured profile exactly reproduced the saved six-stage
gate counts and padded row counts. All new reports remain unregistered:
actual-key builds are needed before claiming exact circuit fit. The large
leaf is a padded synthetic relation at the source trace size, not the source
R1CS compiler output.

| Profile | Leaf rows | Three standard stages | High-rate rows | Terminal rows | Terminal gates before build |
| --- | ---: | --- | ---: | ---: | ---: |
| Verified reduced-parameter probe | 16,384 | 8,192 each | 8,192 | 8,192 | 6,715 |
| First finite retune, source-sized leaf | 524,288 | 16,384 each | 16,384 | 32,768 | 18,555 |
| Shorter folds, source-sized leaf | 524,288 | 16,384 each | 16,384 | 16,384 | 13,156 |

The shorter-fold profile uses the following inner parameters. Fold selection
uses arity 16 and stops at the indicated final-degree bit limit.

| Stage | Rate bits | Queries | Work bits | Final-degree bit limit | Actual folds |
| --- | ---: | ---: | ---: | ---: | --- |
| Leaf | 6 | 32 | 32 | 7 | [4,4,4] |
| Each standard | 6 | 30 | 24 | 6 | [4,4] |
| High-rate | 7 | 26 | 24 | 6 | [4,4] |

It omits stock leaf blinding: the separate terminal is the privacy boundary,
and intermediate proofs must remain private. All five inner stages use three
PLONK repetitions. The terminal index keeps 37 routed wires, 16 configured
constant slots, and 512 masking rows. Its final external parameters still
require selection.

## Security and size status

The first finite retune's inner coefficient sum had exponent 92.95 after
accounting for its actual geometry. The shorter-fold profile improves this
to 101.34 under the conservative analysis and 101.99 under the reviewed
singular-point refinement. These are coefficients before adaptive challenge
budgets, hash assumptions, public-input binding, and the terminal contribution;
they are not whole-chain security levels.

The refinement completes undefined divided differences with zero and assigns
singular original paths zero weight. Actual inverse constraints exclude those
paths from successful verification. This removes the full-coset charge while
retaining trace-subgroup avoidance. The concrete recursive-hash assumption must
cover the revised predicates. No protocol change is required.
[Transfer argument](PLONKY2_INNER_AFFINE_TRANSFER.md) ·
[Whole-chain accounting](PLONKY2_SECURITY_TARGET_ACCOUNTING.md).

At the final 16,384-row geometry, merely copying the earlier compact settings
(rate bits 11, nine queries, folds [4,3]) gives a 43,123-byte modeled complete
packet ceiling and a 7,340,032-byte preinstalled coefficient key. The earlier
proposed capacity constants yield only a 99.35-bit terminal coefficient, so
this is not an accepted final profile. Both the list cap and finite affine
exception bounds remain explicit, unproved capacity premises.
[Capacity assessment](PLONKY2_AFFINE_CAPACITY_ASSESSMENT.md).

The completed finite terminal screen concerns the larger, first-retune
32,768-row terminal. Its smallest checked ceiling is 56,383 bytes, with 40
work bits and 270 GiB of dense wire evaluations. It is a size projection, not
a runnable laptop recommendation or an emitted proof. The smaller final
geometry has not yet received that full terminal retune.
[Finite geometry screen](PLONKY2_AFFINE_FINITE_GEOMETRY_SCREEN.md).

## Preserved state and next work

The private checkpoint archive is
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-inner-affine-geometry-20261208-01.zip`.
Its adjacent receipt records the archive and manifest SHA-256 values and
read-back verification. It includes the complete modified backend, vendored
dependencies, previously verified synthetic proofs, geometry reports and logs,
analysis tools, documentation, and replay recipes. Storage is local disk;
no off-machine backup is claimed. The older clean-replay checkpoint and frozen
application baseline remain separate and unchanged.

Resume by repricing the terminal on the 16,384-row geometry, then choose one
complete chain budget for each mode. A lower-query high-rate inner stage is
the next geometry candidate; its arithmetic shortlist is saved. Check actual
keys before proving, and integrate the selected profile with the real source
compiler only after the geometry and security ledger agree. Do not present
the 40 KB target, capacity constants, or a chain security level as achieved.
