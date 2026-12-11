# Smaller complete hash-based proofs

Research snapshot: 2026-12-03. This note compares complete arguments and identifies
constructions worth costing for the ZisK wrapper. It does not report new local
proof executions.

Our implemented public-second mode has a maximum full-shape submission bound of
108,584 bytes (106.0390625 KiB), including the public statement and envelope.
The comparable Johnson profile has a 164,360-byte (160.5078125 KiB) bound.
These are serialization bounds for the full geometry, not emitted full-size
ZisK proofs. The 104,520-byte terminal-mask proposal is not implemented.
See [current evidence](SMALL_WRAPPER_STATUS.md).

Published proof sizes below retain the authors' units. They have not been
normalized to our public-statement and envelope accounting, security ledger,
or verifier-key registration convention.

## Plonky2: terminal recursion is the strongest engineering lead

The [Plonky2 paper, section 8](https://docs.rs/crate/plonky2/latest/source/plonky2.pdf)
reports approximately 43 kilobytes for a complete recursive proof, using code
rate 1/256 and taking approximately 11.6 seconds on a 2021 MacBook Air.
Its surrounding evaluation targets 100 bits of conjectured soundness. This
is a final argument size, not a PCS-only measurement. The paper does not
separately identify the ZK setting of that measurement.

The actual [size-optimized recursion test](https://github.com/0xPolygonZero/plonky2/blob/main/plonky2/src/recursion/recursive_verifier.rs#L286)
first reaches a 4,096-row recursive circuit. Its terminal parameters use
rate 1/256, ten queries, twenty grinding bits, one Merkle root, size-minimizing
folds and 37 routed wires. It uses Poseidon for intermediate proofs and Keccak
for the terminal commitment hash. The configuration inherits ZK disabled.
The helper supplies the child verification key as a witness and does not
expose the child public inputs as the outer statement. A production experiment
must bind the accepted key and public statement.

The [repository security section](https://github.com/0xPolygonZero/plonky2#security)
qualifies the default FRI target as conjectured and notes a roughly 95-bit
estimate for its default Poseidon parameters. Thus 43 KB is a useful design
lead, not a demonstrated result at our security parameters. The repository is
archived; the published implementation remains useful as a reference.

The mechanism is recursion to a small circuit followed by aggressive terminal
expansion. Applying rate 1/256 directly to our entire 2^24-row circuit would be
a different cost model. A different original workload does not by itself
invalidate the recursive size comparison; we must cost the bridge into the
recursive verifier and any additional shrinking steps.

## ZK can be established before the terminal compressor

Consider an inner proof of the public statement x under a registered key.
Suppose this proof is ZK. A terminal prover receives x, that proof, public
verifier data and fresh independent randomness. Its circuit checks the inner
verification relation and binds x and the registered key. It receives neither
the original application witness nor the inner prover's private randomness.

In this interface, the terminal prover is efficient postprocessing of an
already-ZK distribution. The privacy simulator can simulate the inner proof
and run the terminal prover on it. The terminal proof system therefore need
not independently hide its witness to preserve privacy of the original
application witness. This observation does not replace the soundness argument:
recursive knowledge composition, statement/key binding and the shared-oracle
simulation must still be established for the chosen protocols.

[PIRANHAS, section V-B](https://www.ndss-symposium.org/wp-content/uploads/2026-f526-paper.pdf)
uses this architecture: a ZK attestation followed by ordinary recursive
Plonky2 wrappers. Table II reports a 130 KB aggregate proof. The application
uses Schnorr signatures and Pedersen commitments, so it is evidence for the
compression/privacy architecture, not an example of an entirely hash-based
application.

For us, the candidate flow is ZisK proof, then our ZK wrapper, then an ordinary
terminal compressor. Sending a non-ZK ZisK proof directly to an ordinary
compressor would not supply this privacy argument.

## SmallWood+: smaller full ZK proofs for structured computations

[SmallWood+](https://eprint.iacr.org/2026/2880), Table 1, reports complete
arguments of 18.1 KB and 63.1 KB for one and one hundred Keccak permutations.
Section 6.2 describes 38,400 Boolean multiplications per permutation, giving
3.84 million for the larger example. The sizes are validated with a SageMath
prototype. The arithmetic comparisons explicitly target 128-bit security;
the exact security normalization of the Keccak table needs a separate check.

Its sum-check/GKR compiler reduces what the commitment scheme must cover.
It supports hiding multilinear evaluations and ZK ring switching. The paper
reports sub-100-KB layered-circuit arguments through 2^18 gates over 64-bit
fields. This does not establish the size of our 2^24-row, three-column
relation. The relevant experiment is to cost committed input and intermediate
states for the actual verifier, rather than substitute a PCS while retaining
our current witness layout. No public SmallWood+ implementation was located;
the [official SmallWood repository](https://github.com/CryptoExperts/smallwood)
contains the earlier prototype.

The [ML-DSA application](https://eprint.iacr.org/2026/2961), Table 9, reports a
measured 86.5 KB complete proof for one ML-DSA-44 signature on a hidden
32-byte message. Its security table bounds bad-challenge probability per
fresh classical random-oracle trial after grinding; additional oracle events
are accounted separately. Its stated at-least-128-bit entry must not be read
as an unconditional overall theorem. The proof system is hash based; the
ML-DSA application separately relies on lattice assumptions.

## Other useful evidence and exclusions

- [Epoch's November update](https://shieldedlabs.net/epoch-post-quantum-shielded-pool/)
  claims that sub-100-KiB, 128-bit STARKs are achievable for narrow transaction
  tasks. The project is still designing circuits and choosing commitments.
  This is an explicit expert claim, not a published matching benchmark.
- [ZK-WHIR, Table 2](https://eprint.iacr.org/2026/391.pdf#page=14) reports
  165.06 KiB for evaluating a polynomial with 2^24 field elements, using
  256-bit binary fields, Johnson MCA and a 100-bit target including grinding.
  This is an evaluation argument, not a full circuit proof.
- [Current Spartan-WHIR](https://github.com/ethereum/spartan-whir#selected-results-2026-09-08)
  reports a 1,838,906-byte median compact full-ZK proof for a 2,048-byte
  SHA-256 workload at its 116-bit Johnson configuration.
  The much smaller [earlier benchmark](https://hackmd.io/Fi3pzAMyQlmKUbHSWRXIrQ)
  uses 80-bit capacity parameters and explicitly leaves ZK to future work.
- [Canopy's WHIR harness](https://github.com/randomshuffle/canopy-system/blob/main/experiments/whir/README.md)
  does not serialize a complete Canopy-WHIR argument. Its component sizes
  should not be compared directly with our complete submission.
- [leanVM](https://github.com/leanEthereum/leanVM#benchmarks) reports
  203.6 KiB for 1,400 XMSS signatures and 260.0 KiB for two-to-one recursion.
  The README does not establish ZK for those benchmark configurations.

## Choose the proof system separately at the final recursion levels

The comparison has two independent design axes: how many shrinking recursions
to perform, and which complete proof system to use at each level. In
particular, a multilinear/WHIR inner proof can be followed by a univariate
PLONK/FRI proof of its verifier. The switch need not happen at the first wrapper.

Univariate versus multilinear arithmetization is distinct from FRI versus WHIR.
The [WHIR protocol](https://eprint.iacr.org/2024/1586) tests constrained
Reed-Solomon codewords and supports both univariate and multilinear claims.
Replacing only the PCS does not eliminate the outer protocol's sumcheck
messages. Replacing the full terminal backend changes those messages, but
also introduces a different set of quotient, permutation and evaluation
claims. Their total communication must be counted.

Cost these schedules for the same application statement and an equal composed
security target:

| Schedule | Purpose |
| --- | --- |
| Current direct ZK wrapper | Existing communication baseline |
| ZK wrapper, then ordinary multilinear/WHIR recursion | Measure shrinking without changing the outer protocol family |
| ZK wrapper, then a final univariate PLONK/FRI verifier proof | Measure switching only at the final level |
| ZK wrapper, then PLONK/FRI shrinking and terminal compression | Measure whether switching earlier produces a smaller final verifier circuit |

Vary the number of shrinking steps until adding a step ceases to improve the
final size enough to justify its computation. The first cross-system verifier
must check the complete source transcript and bind its statement and registered
key. Goldilocks and quadratic-extension arithmetic can remain native; the
current wrapper's BLAKE3 and AES checks require their own circuit gadgets.

Keep ZK placement equal in the comparison. Once the inner proof is ZK and the
postprocessing interface above applies, either terminal backend can be
ordinary. Do not attribute savings from omitting terminal masking to FRI or to
univariate arithmetization. Count outer messages, all commitments and openings,
authentication paths, grinding tickets, public inputs and the envelope. Include
the security loss from every recursion level in the composed ledger.

## Next experiment

First cost a terminal compressor for our actual verifier. Include the existing
hash and AES checks, field arithmetic, registered-key binding, public statement
and complete final serialization. Compare a direct compression circuit with
one or more shrinking recursions. Recompute both Johnson and capacity security
ledgers instead of importing Plonky2's advertised bits.

In parallel, derive a SmallWood+ SVCS/GKR cost for the same verifier, with
explicit committed-input and intermediate-state counts. These are distinct
design options; neither the 43 KB recursive result nor the 63.1 KB Keccak
result is currently a size prediction for our application.
