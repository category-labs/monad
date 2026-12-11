# Phase 3 wrapper acceptance

This records the original acceptance baseline. The subsequent
[compression integration](COMPRESSION_INTEGRATION.md) produced two verified
184.10–185.29-KiB submissions that meet the 192-KiB comparison ceiling.

Completed 2026-12-01 using Sol workers. Two complete wrapper proofs of the
accepted L2 fixture were serialized and verified in separate processes
using public files only. The rejection suite and a final positive replay
passed. Phase 3's correctness and calibrated-baseline exit criteria are met.

The complete submissions are **290,516 and 289,812 bytes**. Both exceed the
192-KiB comparison ceiling. Proving takes approximately 6.5 minutes per
proof on the recorded CPU path. These size and latency misses remain open;
the implementation has not reached the 128-bit profile or Monad integration.

## Implementation

The [wrapper driver](adapter/WRAPPER.md) connects the accepted Phase 2
relation and witness placement to Hypercat's Goldilocks/quadratic
ZK-HyperPlonk and ZK-WHIR path. It writes a canonical complete proof and
209-byte statement, with 269 total framing/statement bytes. An independent
verifier process reconstructs its key from a registered public package.
The registration digest authenticates the fixed commitments as well as the
circuit and parameter identities.

Hypercat has complete Goldilocks proof and PCS codecs, public-only verifier
key construction, and a streamed MulPerm parameter-identity calculation
that avoids allocating the prover's dense bitplanes in the verifier.
The full-size reduction mask needs 32 quadratic fields per Merkle leaf.
The Goldilocks BLAKE3 compressor now supports that width through its existing
canonical batched hash path. Ordinary and paired leaf tests compare against
reference BLAKE3. This extension leaves the protocol parameters unchanged.

Both proofs used fresh OS-seeded randomness and the same preprocessing and
allocated workspaces. Both witness and early mask commitments changed.
This check detects accidental randomness reuse; it does not prove zero
knowledge.

## Acceptance evidence

The verifier directory initially contained exactly the public circuit,
profile, manifest, informational ledger and two submissions. The verifier
loaded no raw witness, inner proof, prover state or private input receipt.
The trusted manifest digest came from the accepted preprocessing result,
independently of the copied package. Its value was
`f8a9bdf4b5821276ece9f3f0a9ad63391c8d4bb8cac722f96ce344994dc3d7d5`.

Both fresh verifier processes accepted after canonical decode/reencode
equality. The first process additionally rejected an ABI-valid altered
statement, altered program key, and proof mutations at four offsets.
Truncation, trailing proof bytes and wrong registration also failed.
The original proof still verified after those checks reused the workspaces.

All 22 adapter tests passed locally and in the locked Linux release build.
Scoped Hypercat tests cover the Goldilocks outer/PCS codecs, public-only
verifier reconstruction, compact MulPerm identity, reference leaf hashes,
and existing Koala codec behavior. A source review checked that the codec
covers the verifier's transmitted fields and bounds variable decode counts.

The root audit checked all 793 source-manifest files against the local
repositories, the accepted binary hash, and all 19 exported report hashes.
Both verifier reports reproduce the prover's complete ledger and package
identity. Private comparisons confirmed that the raw witness and statement
match the Phase 2 acceptance receipt. Repeating raw witness generation
produced byte-identical output. No witness-dependent receipt was exported.

## Complete bytes and measured costs

| Component | Proof 0 | Proof 1 |
|---|---:|---:|
| PCS suffix | 280,223 bytes | 279,519 bytes |
| Outer proof prefix | 10,024 bytes | 10,024 bytes |
| Statement and submission header | 269 bytes | 269 bytes |
| Complete submission | 290,516 bytes = 283.71 KiB | 289,812 bytes = 283.02 KiB |
| Prover call | 390.461 s | 394.901 s |
| Serialization and file write | 1.002 ms | 2.085 ms |
| Fresh-process key loading | 15.978 s | 15.976 s |
| Canonical proof verification after loading | 3.570 s | 3.632 s |

The outer prefix contains 624 quadratic field words, four magic bytes and
a 36-byte grouped commitment. The submission adds a 60-byte header and
209-byte statement. The registered public package occupies 12,153,340 bytes,
including its informational ledger. It is reusable and excluded from the
per-batch submission. In-memory public indexes occupy additional space.

The complete proving process took 843.62 seconds for both proofs and
preparation, with **44,414,992 KiB peak RSS = 42.36 GiB**. Its measured
preparation stages were 3.408 seconds for relation/index construction,
0.410 seconds for lowering/witness placement, 0.604 seconds for preflight
validation, 1.995 seconds for PCS preparation, 45.084 seconds for fixed
commitments/MulPerm preprocessing, and 3.604 seconds for outer allocation.
The raw-witness generation script was timed separately at 0.13 seconds and
44,580 KiB peak RSS, including artifact checks, the witness call, file writes
and receipt creation. Retained outer field scratch is 11,542,761,128 bytes; retained PCS
scratch is 3,318,156,419 bytes. Those components exclude indexes and
commitment state and must not substitute for the process peak.

The plain verifier process took 19.84 seconds including loading, decoding,
verification and teardown. Its peak RSS was 3,162,468 KiB, approximately
3.02 GiB. Retained outer verifier scratch is 536,884,328 bytes and PCS
verifier scratch is 16,837,243 bytes. Public permutation-index evaluation
still scans the registered circuit; this baseline is not a succinct-time
verifier. Proof decoding/reencoding took approximately 1.5 milliseconds.

These are two sequential bring-up proofs and two fresh-process checks on
Peach's Ryzen 9 7950X, not benchmark medians. The prover was observed using
one CPU core. It selects the portable Goldilocks MulPerm path; the existing
AVX-512 MulPerm specialization uses KoalaBear quartic arithmetic. No GPU or
GPU transfer was used. OS caches were not flushed. Package distribution is
setup work and was not included in the proof-call measurements.

## Security scope

The wrapper uses native Goldilocks arithmetic, quadratic challenges and
BLAKE3 authentication, with no discrete-log or curve assumption in the
proof stack. Both prover and verifier recomputed **100.00485386787956 modeled
soundness bits** and **126.999999999328 honest-verifier privacy bits**.
The target is 100 bits for each quantity.

The [ledger](results/phase3/ledger.json) assumes conditional full-rate
agreement (`rs-full-rate-acfy-conj-5.6-c111`) and an aggregate authentication
error at most 2^-128. Its statistical privacy bound applies to the
interactive ideal-primitive model. These calculations and execution checks
do not establish a noninteractive Fiat–Shamir theorem or a full protocol
audit. Phase 4's 128-bit outer profile is not implemented here.

Anne's pinned guest, the accepted Phase 1 fixture and Phase 2 relation are
unchanged. Outer proof acceptance does not resolve the guest's application
authorization dependencies or strengthen the inner proof chain's security
bound.

## Reproduction and next work

The [public records](results/phase3/README.md) contain exact source manifests,
build identities, serialized-byte ledgers, stage times and verification
receipts. The [driver guide](adapter/WRAPPER.md) gives the proving and
verification commands. Its prover report deliberately leaves
`verified_in_separate_process` false: the separate verifier reports and
aggregate acceptance receipt establish that subsequent step.

The private cache is `/home/prindal/.cache/zisk-wrapper-phase3`. Accepted
runs are `prove.J0bfYlcY`, `verifier.TLKICu5o` and `raw-duration.Tmp3oRiw`.
The initial `prove.OUkgNQuL` attempt stopped during workspace construction;
it contributed no accepted proof. The width-32 leaf extension fixed that
backend limit without changing the calibrated parameters.

Both repositories remain on `rindal/zisk-wapper`. Monad remains based on
Anne's `3e01251d5df91144c1a8cd282bc3a53a44ed394a`; Hypercat remains based on
`75cf1cdbf640fc51c8947acfe895887140b14b47`, with the recorded existing work
and wrapper changes. Nothing was committed or pushed.

Next, retain these accepted artifacts as the regression baseline. Capture
Hypercat's existing phase/detail timers in one controlled run before
prioritizing Goldilocks kernel optimization. Phase 4 should begin with a
small complete proof using the larger challenge field and authentication
policy before repeating this expensive real-circuit run. Size and latency
optimization remain Phase 5 work; this acceptance does not start either phase.

Subsequent [profiling](PROFILING.md) is complete: MulPerm consumes 90% of
proving time, and its second group round 1 consumes 47% of the whole call.
The report records the verified instrumented runs and recommends the first
kernel optimization. No optimization has been implemented.
