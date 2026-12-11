# Repeated-stage native-ZK prototype and private claim contract

The Hypercat reference at `exploration/november-zk-iop` now supports repeated
fold/switch iterations. Each transition preserves the folded application
data, prior auxiliary data, structured-mask coordinates, and encoding seed.
Fresh independent masks protect each subsequent sumcheck.

The private common-point interface commits polynomial tables and one private
pool before accepting public linear claims. Its `open` operation consumes
the prepared commitment state. The implementation includes a versioned codec
and a verifier that reconstructs each carried linear form without prover
state. Details and the layout equations are in Hypercat's
`exploration/november-zk-iop/CHAIN.md`.

## Observed run

The default fixture contains three 64-element tables and a 659-element
private pool. It opens two mask-only claims and three masked evaluations at
one common point. These are synthetic claims exercising the intended
contract, not claims produced by the real outer MulPerm protocol.

| Item | Result |
| --- | ---: |
| Fold/switch iterations | 2 |
| Committed code stages | 3 |
| Rows per code | 2,048 |
| Queries per stage | 144 |
| Strict degree bounds | 359 / 237 / 383 |
| Proof | 234,592 bytes / 229.09375 KiB |
| Explicit public statement | 53,204 bytes / 51.95703 KiB |
| Conservative interactive event union | 101.3550 bits |

The separate verifier process decoded and accepted the emitted files. Its
replay digest matches the prover:

    4639280123f4ad917e1f1ff9a60681ee4e0317f6ecccb1b0b87de9b845822fc4

Proof bytes are fully accounted for:

| Component | Bytes |
| --- | ---: |
| Merkle siblings | 202,752 |
| Queried field values | 23,040 |
| Terminal blinded message and seed | 6,128 |
| Query indices | 2,304 |
| Fold messages, destination roots, OOD answers | 288 |
| Terminal fresh root and blind claim | 48 |
| Header | 32 |

This uses individual authentication paths, explicit dense public covectors,
and 16-byte extension elements. It is not a measurement or size forecast of
the full compact ZisK wrapper. No performance benchmark was run.

## Checks and limits

All 15 release tests passed. The six new tests cover carry layout and event
enumeration; one/two/three iteration replay; commitment ownership; mutation
at every stage and claim boundary; malformed codecs; and the joint
claim-conditioned privacy rank across two switches.

For the small rank fixture, each of two fixed verifier coin schedules gives
randomness rank 43. Adding every one of the 17 independent witness variations
preserving all three public claims leaves rank 43. The view includes all
transmitted field values and excludes cryptographic hash strings. This is
finite ideal-view regression evidence, not a universal ZK proof.

The 101.3550-bit figure is the sum of 13 interactive proximity-error events,
with unique-decoding lists, no capacity conjecture, and no grinding credit.
It does not certify the emitted Fiat-Shamir proof. The general composition,
Fiat-Shamir/Merkle compilation, and private-tape expansion obligations remain.

The production wrapper has not been migrated. Its previously documented
private-mask handoff problem remains; this experiment does not change that
status. No earlier compact proof artifact is relabeled as ZK.

## Next step

Connect the real outer claim producer to this contract on a small instance.
Bind the joint source commitment before outer challenges, reconstruct the
covectors from the verified outer transcript, and check the combined
outer/inner view for leakage. Establish that boundary before carrying over
compact multiproofs, full-scale tuning, or an 8-byte source representation.

Reproduction commands are in Hypercat's `CHAIN.md`. Artifacts, logs, source
hashes, and observed validation are in
[results/november-multistage](results/november-multistage/README.md).
