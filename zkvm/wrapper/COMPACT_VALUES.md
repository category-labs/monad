# Compact fresh-value encoding

The subsequent [public-selector experiment](PUBLIC_SELECTORS.md) establishes
a 2.014-ms direct evaluator and inventories another 33,424 bytes of removable
payload. It has not yet changed the proof protocol or the measured sizes below.

Two complete compact submissions measured **182,888 and 183,560 bytes**
(178.60 and 179.26 KiB). Each saves exactly **6,816 bytes** compared with the
full encoding of the same proof. Both compact submissions passed public-only
verification; the first also passed the rejection suite. The frozen compression verifier
accepted both full counterparts.

The 192-KiB comparison ceiling remains met. The 128-KiB objective remains
51,816–52,488 bytes away. This change removes redundant wire values without
changing the compression profile, commitments, transcript or security ledger.

## What is omitted

The existing base-case verifier checks an identity of the form

\[
L(x)=f_{\mathrm{fresh}}(x)+\gamma f_{\mathrm{carried}}(x).
\]

Here `L(x)` is the randomized encoding of the disclosed blinded coefficients,
evaluated with the existing RS evaluator. The transcript determines `gamma`
and the queried row. For the main oracle, the carried value is the original
authenticated source row folded with the transcript challenges. For each mask
oracle, it is the carried value in the corresponding lane and code domain.
The verifier can therefore reconstruct the fresh value by subtraction.

In these proofs, the omission consists of:

| Values omitted | Bytes |
|---|---:|
| Fresh mask opening values | 6,528 |
| 18 queried fresh-main values, at 16 bytes each | 288 |
| **Total** | **6,816** |

Fresh-main leaves contain four field values. Unqueried neighbors in those
leaves remain on the wire. Queries sharing a leaf omit their distinct queried
positions once each. Mask padding lanes are reconstructed as zero, as in the
prover's encoding, and the complete reconstructed leaf is authenticated.

The verifier independently derives all omitted positions from the transcript.
It reconstructs fresh values into scratch and applies the original Merkle
checks, including atomic checks for paired roots. The compact proof object
remains immutable. Thus omitted values do not become unchecked advice: they
are supplied deterministically to the existing authentication relation.

## Format and API

The compact outer and PCS tags are `HZG2` and `HZW2`; full encodings retain
`HZG1` and `HZWG`. Both use the same registration format and PCS parameters.
The new verifier accepts either explicit encoding. The frozen verifier accepts
the full controls; it does not understand the compact format.

The prover records omission offsets from its existing query derivation, so
encoding requires no transcript replay or extra verification. These offsets
are encoder-only metadata and are absent from the wire and proof equality.
A full proof decoded without this context cannot be compact-encoded blindly.
Compact decoding followed by compact re-encoding remains canonical.

Production PCS callers invoke `prepare_compact_openings` once during verifier
workspace setup. The measured profile adds 14,464 retained scratch bytes and
performs no heap allocation in the verification path. Dense-only callers keep
their existing allocation. The direct base-case convenience API can allocate
scratch for a compact call. Compact joint-final geometry with `G != A` is
explicitly rejected at encoding and decoding; full encoding remains available.

## Full-run results

| Measurement | Proof 0 | Proof 1 |
|---|---:|---:|
| Compact submission | 182,888 B | 183,560 B |
| Paired full submission | 189,704 B | 190,376 B |
| Exact saving | 6,816 B | 6,816 B |
| Prove | 158.166 s | 158.497 s |
| Compact verification after loading | 3.571 s | 3.607 s |
| Full verification with frozen verifier | 3.547 s | 3.580 s |

Mean proving time is 158.331 seconds, versus 158.330 seconds in the previous
run. Compact verification averages 3.589 seconds. The new verifier also
verified full proof 0 in 3.569 seconds. These are two sequential single-core
calls, not benchmark medians. The cold first compact submission took 217.983
seconds; the two-proof process took 378.55 seconds and peaked at 44,536,036 KiB
RSS. Source ZisK proof generation is excluded.

The first compact submission reconciles as follows:

| Component | Bytes |
|---|---:|
| Merkle siblings | 89,920 |
| Opened values | 47,840 |
| Terminal disclosures | 22,656 |
| Other PCS fields, framing and padding | 12,179 |
| Outer proof, statement and header | 10,293 |
| **Total** | **182,888** |

The difference between these full controls and the previous full proofs comes
from randomized authentication paths. The paired encoding comparison isolates
the codec saving: it is 6,816 bytes in both cases, or 3.59% of their mean full
size.

## Validation and remaining work

Linux passed 39 WHIR tests, 5 outer-proof tests and 23 adapter tests. Windows
passed the final 23 adapter tests. The checks cover shared-leaf queries,
duplicate/unsorted rows, incorrect value counts, changed collateral values and
siblings, invalid offsets, unsupported geometry, exact wire tags, truncation,
trailing bytes and legacy full-format round trips. The original dense Koala
workspace-budget assertion remains unchanged and passes.

Both compact proofs passed public-only verification, and the first also passed
the rejection suite. Both full controls passed the frozen verifier, and the new
verifier accepted a full control. An independent structural audit confirms
unchanged outer data, nonfresh PCS fields and all authentication siblings,
retained fresh-main values in order, and exact byte differences. The
cryptographic verifier, rather than that structural audit, checks the derived
omission positions and reconstructed leaves.

The prover and verifier reproduce the previous ledger exactly: approximately
100.5812 bits of conditional interactive soundness and 127 bits of
honest-verifier privacy under the existing ideal-primitive model. The original
full-rate agreement, aggregate BLAKE3 binding and Fiat-Shamir qualifications
remain in force. This is still the 100-bit comparison profile.

Next, investigate an efficient public-selector evaluator. Fixed-column
openings contribute 33,344 bytes in the first compact proof. Removing them
requires authenticating their evaluations from the registered circuit without
an expensive dense scan, and still would not by itself reach 128 KiB. This is
a component cost, not a validated projection for a changed protocol.

[Records and replay scripts](results/compact-values/README.md) pin the source,
binaries, exact wire audits, paired comparisons and verifier receipts.
Nothing was committed or pushed.
