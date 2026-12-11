# Actual outer integration and measured multiproof savings

The experimental November reference now connects real masked MulPerm
messages to the private common-point interface. It also supports a Merkle
multiproof codec that reconstructs the original paths, preserving the
existing verifier and transcript.

| Measurement | Full paths | Multiproofs |
| --- | ---: | ---: |
| Exact previous 659-element fixture, proof only | 234,592 B / 229.09 KiB | 88,544 B / 86.47 KiB |
| Actual 64-row outer circuit plus inner proof | 236,260 B / 230.72 KiB | 88,484 B / 86.41 KiB |

The first comparison uses exactly the saved proof, not a rerun. Decoding
recovers its full bytes and original digest. Its separate dense statement
remains 53,204 bytes, making combined communication 138.43 KiB.

The second proof covers a fixed multiplication/copy circuit using Hypercat's
actual fully masked gate-batched MulPerm kernels. It has three 64-element
tables and a 141-element mask pool. The verifier reconstructs its point and
all five covectors, so no dense claim statement accompanies the proof.
Verifier-owned circuit and parameter data are excluded from that per-proof
total. This is not the full ZisK verifier circuit.

The composed compact proof contains 55,872 bytes of Merkle siblings, 22,144
bytes of queried values, 5,600 bytes of terminal reveal, 2,304 bytes of query
indices, 368 bytes of other inner data, and 2,196 bytes of outer payload and
framing. Its full and compact encodings both passed fresh-process verification:

    921dba83f6db457e1a875192c8deedc441a7574f6040f6a855dfeaa6a02def41

## What was implemented and checked

The joint commitment binds the witness tables and complete private mask pool
before outer challenges. The outer verifier checks the public permutation
index and masked flattened terminal relation. It reconstructs the two mask
residual claims and three masked witness claims; the inner proof authenticates
all five. The inner transcript additionally binds the full outer transcript
and payload. Expected parameters are supplied by the verifier.

All 20 release tests pass. They include invalid multiplication/copy witnesses,
outer/inner swaps, root/parameter/message tampering, canonical multiproof
decoding, and the existing carry/privacy rank tests. A new combined-view
regression finds mask translations for two different satisfying witnesses
that match all 90 outer and 66 inner field values, for two fixed coin
schedules. This is finite coupling evidence, not a general simulator proof.

The bridge is feature-gated under `experimental-native-zk`; it does not
register a production PCS or change the current wrapper's privacy status.
Implementation and complete protocol notes are in Hypercat:

- `exploration/november-zk-iop/OUTER.md`
- `exploration/november-zk-iop/src/outer.rs`
- `exploration/november-zk-iop/src/compact.rs`
- `hypercat/src/ml_plonk/hyper/native_zk_fixture.rs`

The interactive inner ledger is about 100.86 bits, with no grinding or
capacity conjecture. Outer soundness composition, general simulation and
extraction, Fiat-Shamir/Merkle compilation, private-tape expansion, and the
8-byte source boundary remain open. This does not establish a 128-bit-secure
or full-scale sub-128-KiB ZisK wrapper. No latency benchmark was run.

Next, extend the application adapter and geometry toward the actual wrapper
circuit and measure size growth. The compact decoder currently expands paths
for the existing verifier; direct multiproof verification is a later speed
improvement.

Artifacts and hashes are in
[the outer run](results/november-outer-compact/README.md) and
[the exact previous-proof comparison](results/november-multistage-compact/README.md).
