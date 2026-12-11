# Direct-selector wrapper integration

Two complete submissions measured **148,752 and 148,784 bytes**
(145.27 and 145.30 KiB), and both passed public-only verification. The first also
passed the rejection suite. This is an observed **18.8% reduction** from the
previous compact runs. The 128-KiB objective remains **17,680–17,712 bytes away**.

This implementation replaces the five fixed-selector PCS claims with exact
evaluation from the registered circuit. The PCS source group is `[3]`: only the
three witness polynomials remain. The outer gate relation, witness masks,
sumcheck masks and query schedule are preserved.

## Key and protocol changes

Hypercat owns a private `PublicSelectorProgram<Base>` in each direct-selector
key. Construction reads the exact compiled fixed columns in their canonical
order, including erased `UNUSED` terms and padding. It builds the shared
interpolation program described in [the evaluator experiment](PUBLIC_SELECTORS.md)
and computes a domain-separated BLAKE3 digest of the canonical selector tables.
The digest includes field-element byte width, row count and column count.

The application parameter identity binds this digest and the explicit
`direct-selectors-v1` mode before proof challenges are generated. The public
verifier rebuilds the program and digest from its registered circuit and checks
the expected parameter identity. It does not accept a prover-supplied evaluator
or unchecked callback. The adapter additionally checks the selector digest in
its authenticated manifest. Its package format is `monad-zisk-public-package-v3`.

The verifier evaluates all selectors once in the deferred gate-terminal
callback, at the transcript-derived row point. Evaluation uses caller-owned
scratch allocated during verifier setup. The prover retains the selector tables
for its gate sumcheck but omits their terminal evaluation loop and PCS sources.
No selector values are carried in the proof.

The remaining PCS claims are the three masked witness evaluations and two
sumcheck-mask evaluations. The ten-claim capacity remains conservative; this
integration does not retune the 28/15/13 switch queries, 18 final queries or eight
mask queries. The gate still has five fixed columns. Gate-column count and PCS
source count are deliberately separate.

The full and compact Goldilocks outer tags are `HZG3` and `HZG4`. Their PCS
suffixes retain `HZWG` and `HZW2`. Legacy Goldilocks encodings use `HZG1`/`HZG2`;
the decoder checks the requested mode, and verification independently checks
key/proof mode agreement. The legacy Hypercat API remains available and its
round-trip test passes. The adapter is registered specifically for the new
mode. The existing Koala codec rejects direct-selector objects; this integration
does not introduce a Koala direct-selector wire format.

## Full-run measurements

| Measurement | Proof 0 | Proof 1 |
|---|---:|---:|
| Complete compact submission | 148,752 B | 148,784 B |
| Paired full submission | 155,568 B | 155,600 B |
| Prove | 157.334 s | 157.502 s |
| Compact verification after loading | 3.654 s | 3.601 s |
| Cold verifier loading | 17.651 s | 17.607 s |

Mean proving time is **157.418 seconds**, versus 158.331 seconds previously;
mean verification after loading is **3.627 seconds**, versus 3.589 seconds.
These are two sequential internally profiled calls on one CPU, not benchmark
medians. They show little change to the main proving cost.

Prover preprocessing fell from **48.967 to 31.419 seconds**. The cold first
submission took **199.640 seconds**, versus 217.983 seconds, and the two-proof
process took **358.92 seconds**, versus 378.55 seconds. Peak RSS was
**38,771,880 KiB (36.98 GiB)**, down from 44,536,036 KiB (42.47 GiB). These
measurements exclude generation of the source ZisK proof and witness.

Cold verifier loading increased by about **two seconds**, from 15.62 seconds
to 17.63 seconds, because it compiles and hashes the selectors. Key reuse
amortizes that work. The verifier's retained workspace increased by 1,240,784
bytes for selector evaluation scratch and the five output values. The key also
retains its interpolation program. Public circuit tables remain resident; this
change does not implement a smaller public-index representation.

The first compact submission decomposes as follows:

| Component | Bytes |
|---|---:|
| Merkle siblings | 73,824 |
| Opened values | 29,920 |
| Terminal disclosures | 22,656 |
| Other PCS data, framing and padding | 12,139 |
| Outer proof, statement and header | 10,213 |
| **Total** | **148,752** |

The second proof differs by 32 bytes of authentication siblings. Both have
exactly three first-switch source openings and an outer prefix of 9,944 bytes,
80 bytes below the prior prefix. The compact encoding saves exactly 6,816 bytes
against each paired full encoding of the same new proof.

Compared with the two previous compact proofs, the observed reductions are
34,136 and 34,776 bytes. Besides the identified selector payload and its
framing, these differences include randomized Merkle path variation. They
should not be reported as a constant per-proof selector saving.

## Security scope

Exact selector evaluation replaces a claimed public value with its registered
polynomial's value. It introduces no new algebraic soundness error. The key
digest prevents changing selector contents while retaining the same registered
parameter identity, subject to the aggregate hash-binding assumption.

Both key construction paths derive the program from the circuit themselves.
There is no serialized evaluator cache to authenticate. Temporary hash maps
compare complete canonical keys; their internal hash collisions do not merge
unequal field values or interpolation nodes.

The numeric ledger remains approximately 100.5812 bits of conditional
interactive soundness and 127 bits of honest-verifier privacy under the existing
ideal-primitive model. The aggregate BLAKE3 binding assumption of error at most
`2^-128` now explicitly includes selector-table binding as well as Merkle
binding. The full-rate agreement and Fiat–Shamir qualifications remain. This is
the 100-bit comparison profile, not the planned 128-bit profile.

## Validation

Linux passed **39 WHIR tests, 9 outer/evaluator tests and 26 adapter tests**.
Windows passed the nine outer/evaluator tests. Formatting, release build,
default-feature checks and source-provenance audits passed.

The small end-to-end tests cover both legacy and direct-selector protocols,
full/compact round trips, transcript agreement, fresh randomness, altered
witness/mask data and invalid copy constraints. Direct-mode tests additionally
reject modified selector tables, reordered selector columns, wrong expected key
identities and wrong modes. The evaluator is checked against an independent
equality-basis definition, including Boolean coordinates and skipped levels.

The full-run harness generates two proofs sequentially, verifies both compact
submissions using only registered public material, and runs the first through
the existing rejection suite. Both paired full encodings passed. The frozen
previous verifier is used only to replay its original baseline proof; the new
protocol requires the new verifier.

The independent wire audit accounts for every byte in all four encodings.
The paired audit confirms identical outer proof fields, nonfresh PCS data and
authentication siblings between full and compact forms. The prover and public
verifier reproduce the same ledger, and all numeric error bounds match the
previous profile. The selector binding is explicitly included in its hash
assumption.

The subsequent [three-source communication sweep](DIRECT_SELECTOR_SWEEP.md)
projects 134.65-KiB and 127.08-KiB candidates with different compute costs.
The [latency-size experiment](LATENCY_SIZE_EXPERIMENT.md) has measured the
first at 134.94/135.25 KiB with public verification. The 127.08-KiB candidate
remains unmeasured; further grinding-only tuning is the next experiment.

[Records and replay scripts](results/direct-selectors/README.md) pin the input
receipts, source overlay, binaries, security ledger, timing logs and byte audits.
No commits or pushes were made.
