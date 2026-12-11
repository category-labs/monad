# F6 checkpoint — 2026-12-08

F6 is closed for the single-attempt, honest-input, atomic packet/common-failure
experiment in the [joint ZK proof](PLONKY2_FOUNDATION_V1_ZERO_KNOWLEDGE.md).
The external hash is a classical programmable random oracle; private entropy
is ideal uniform randomness. Architecture, backend source, and parameters
are unchanged. This is an internally reviewed mathematical argument with
supporting arithmetic checks, not a machine-checked proof or external audit.

The bound is 37n/q² + epsilon_eval + Q_pre/2^256 + Q_post/q^4, with
epsilon_eval < 2^-139 for every supported query count from 1 through 15.
At n=8192, the denominator-abort term is about 2^-109.79. The result does
not certify 128-bit statistical privacy. Bounded sampling and grinding
failures are reproduced by the simulator rather than charged twice.

The [certificate](results/plonky2-foundation-v1-zero-knowledge-certificate.json)
records exact rational comparisons, a quotient-kernel rank check including
zero and a quadratic point, and verification of all 221 pinned source files.
The finite kernel example supplements the universal proof; it does not prove
the general statement by itself. No simulator, adversarial proof generator,
native proof job, benchmark, or implementation optimization was added.

## Durable local package

Archive:
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-v1-zero-knowledge-f6-20261208-02.zip`

SHA-256:
`ab23b7d82436e121c35ef79e5a679bd61e3716335d266aa04cb7758f55601f6d`

The package contains 247 members and 1,967,321 bytes: F1–F6 notes, all pinned
backend source, five checkers and saved certificates, the F2 theorem source,
the F6 character-bound paper, reproduction instructions, and member hashes.
It contains no private witness or generated proof. No server is needed.
Native dependencies/build products and a ZisK witness bundle are not part
of this mathematical-analysis package.

Every member checksum was verified. A fresh local extraction reproduced
all five F2–F6 certificates exactly as parsed JSON. Validation logs, replay
outputs, source-paper metadata, and the preservation script are at:
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-zero-knowledge-f6-20261208-02/`.
The earlier `-01` package remains intact; `-02` includes final clarification
that repeated oracle addresses reuse table entries and the updated status header.

## Remaining obligations

F7 must assemble the standalone theorem and choose explicit adversary,
simulator, and extractor resource budgets. F8 must finish full source and
interface correspondence, including the common-failure abstraction. F9
must bind the actual ZisK application and establish honest mask-input
provenance. Recursive security, quantum queries, concrete-Keccak security,
timing/diagnostic privacy, and multi-attempt budgets are outside F6.

Next: complete F7 with the fixed parameters and this explicit privacy loss.
Do not resume proof-size or runtime optimization before that foundation closes.
