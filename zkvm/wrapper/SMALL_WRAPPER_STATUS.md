# Repaired small-wrapper candidate

**Direction as of 2026-12-04:** the implemented public-second q18 construction
is [frozen locally](BASELINE_FREEZE.md), with 105,109 bytes modeled expected and
a 108,584-byte complete bound. The next work is the [recursive 40 KB plan](RECURSION_PLAN.md).
The public-second backend stays as the comparison baseline; terminal-mask
compression is deferred. The older v2 accounting below remains historical
evidence. The original Peach application bundle was lost with its disk. A distinct
rebuilt registration completed the [recursive application run](PLONKY2_RECURSION_PHASE3.md).
Its [37 KB baseline](PLONKY2_BASELINE_FREEZE.md) is preserved independently of
the execution host. This does not complete a full-size repaired WHIR proof.

Johnson alternative: both main-code capacity hypotheses can be replaced by
proved Johnson list and scalar MCA bounds. A profile at the current storage
sizes has a complete bound of **164,360 bytes (160.5078125 KiB)** with a
modeled event coefficient comparable to frozen v2. The actual parameter
constructors and codecs pass three synthetic shape checks; no full
cryptographic proof was generated for these parameters. The proposed terminal
compression gives a **160,120-byte (156.3671875 KiB)** target. These finite
search results exceed 128 KiB and are not global minima. See the
[Johnson parameters](SMALL_WRAPPER_JOHNSON.md),
[proof audit](SMALL_WRAPPER_JOHNSON_PROOF.md), and
[codec evidence](results/johnson-codec-implementation/README.md).
The classical random-oracle, ideal-cipher and randomness models remain.

Capacity-based local follow-up: the experimental public-second-sumcheck mode reduces the
full-shape compact submission bound to **108,584 bytes (106.0390625 KiB)**.
The real serializers match this bound on a synthetic maximum-frontier fixture.
Actual 65,536-row proofs pass public verification and both codecs, with
60,315-byte ordinary and 62,011-byte direct-selector compact proofs. These
smaller executions are functional evidence; they are not full-size ZisK proofs.
The registered v2 profile and its ledger below remain unchanged.
The [implementation report](PUBLIC_SECOND_SUMCHECK.md) records 18 passing
outer tests, 61 passing WHIR tests, default and adapter compilation checks,
and the final source/evidence hashes.

The next local construction is [terminal mask compression](TERMINAL_MASK_COMPRESSION.md).
Its complete proposed bound is **104,520 bytes (102.0703125 KiB)**, including
the extra fresh query values and three scalar tickets. The manual soundness
and [simulation arguments](SMALL_WRAPPER_SIMULATOR.md) have been reviewed;
the compression is not implemented. [The retuning report](SMALL_WRAPPER_RETUNE.md)
separates implemented geometry, proposed wire changes, and more expensive
size alternatives. None of this local work requires the unavailable host.

The masking approach has a concrete repair that fits the communication target
under the accepted main-code capacity and affine-MCA hypotheses. The current
codec has a deterministic bound of **118,760 bytes (115.9765625 KiB)** for the
complete compact submission, including its 209-byte statement and 60-byte
envelope. This leaves 12,312 bytes below 128 KiB. It is a size bound for the
registered geometry, not a measurement of a completed full-size ZisK proof.

The expected complete size is approximately 115,136.6 bytes (112.44 KiB).
The earlier 113.44-KiB projection included a conservative reserve and an extra
mask root. The bound charges the current codec's repeated logical roots and
empty vector framing; it does not assume another serialization optimization.
See [the byte ledger](results/small-wrapper-masks/wire-bound.json).

## What changed

The entry protocol keeps the outer private mask pool as an auxiliary witness
at the common opening point. It uses independent masks for the subsequent
sumchecks. Four physical mask containers share one query-row tuple, and the
static container also holds the unused future sumcheck masks. This permits a
joint Johnson list bound instead of multiplying separate mask lists.

Each encoded lane retains its complete query budget plus two seed coefficients.
The terminal fresh-main tree exposes one field element per queried row. Both
OOD points are sampled before either answer. The five initial claims use four
independent batching coins. Addressed Merkle hashing binds the parameter
identity, instance nonce, tree role, and node position.

The soundness accounting also changed. A committed source fixes a received
word and its candidate list before the outer challenges; it does not fix a
single decoded witness. The implemented schedule therefore has 28 outer
grinding tickets and 29 PCS tickets. Every charged adaptive scalar challenge
has its own prefix. The executable profile uses uniform 30-bit tickets; the
cheaper optimized schedule in the model is not the implemented profile.

## Evidence and limits

The actual indexed backend has passed 58 WHIR tests and 15 outer-protocol
tests, including private/common-point composition, public verification,
canonical and compact codecs, repeated proofs, and rejection after nonce or
ticket tampering. The full 2^24-row parameter shape is checked without
allocating its large prover workspace. Its fixed PCS payload is 20,856 bytes,
matching the independent byte reconstruction. Implementation records are in
[the backend report](PRIVATE_COMMON_POINT_IMPLEMENTATION.md).

A 65,536-row AES fixture also completes the actual outer proof with the
target's 16-way folds, three code switches, four physical mask containers,
and all three columns participating in the copy permutation. It verifies
both encodings and checks nonce/ticket tampering and fresh repeated proofs.
Its direct-selector compact proof is 68,507 bytes. The fixture checks all
29 PCS tickets and 20 outer tickets, with four-bit prefix and query grinding.
It is not a run of the full-size, uniform-30 profile, which has 28 outer
tickets. The separate BLAKE3 fixtures remain regression controls.

The new adapter feature is `small-wrapper-v2`, with registration
`monad-zisk-small-wrapper-indexed-v2-uniform30`. It preserves the previous
default and explicitly records `certification: false`. It does not apply the
old automatic security calculator to the repaired protocol.

The argument remains conditional on the accepted main-code hypotheses, a
classical programmable random-oracle model for the hash commitments and
transcript, the AES ideal-cipher model for grinding, and secure random-tape
generation. Neither testing nor the size bound proves these assumptions.
The assembled argument and precise remaining scope are in
[the conditional theorem](SMALL_WRAPPER_THEOREM.md), with separate
[privacy compiler](SMALL_WRAPPER_COMPILER.md) and
[outer simulation](SMALL_WRAPPER_OUTER_AUDIT.md) notes.
The [transcript audit](SMALL_WRAPPER_TRANSCRIPT_AUDIT.md) maps the actual
hash and challenge APIs to those models. The
[wire-bound derivation](SMALL_WRAPPER_WIRE_BOUND.md) accounts for every
serialized component; eight executable model checks pass.
The [conformance audit](SMALL_WRAPPER_CONFORMANCE.md) separates inspected
invariants, executed checks, and the remaining application-level gate.

No full-size repaired ZisK proof has been produced yet. SSH attempts to both
configured remote hosts ended with a connection abort. The accepted private
fixture remains in the existing remote cache; it has not been copied into
the repository. The [full-run package](results/small-wrapper-full/README.md)
prepares serialized proving and independent public-only verification with
source and input receipts.

The application-level acceptance step remains running that package against
the accepted ZisK fixture, verifying both encodings in separate processes,
and comparing the emitted communication with the bound. While the host is
unavailable, continue locally with the public-second mode and terminal mask
compression; the application run is deferred.
