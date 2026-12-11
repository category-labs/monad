# Transcript, hashing, and exact-prefix audit

The inspected transcript and indexed Merkle formats support the conditional
random-oracle proof. The transcript retains the complete framed input stream;
it does not replace that stream with a digest after each challenge. This makes
the mapping to complete Fiat–Shamir prefixes direct. The indexed tree format
hashes a tree identity into a public key, so its compiler also charges identity
key collisions and prequeries. These are 256-bit terms.

This is a read-only audit of the indexed v2 path in Hypercat. It establishes
the source-level mapping and placement below. It does not turn concrete BLAKE3
into a random oracle, or replace the main-code capacity assumptions.

## 1. The oracle model matches the transcript interface

Use three independently tagged ideal interfaces: transcript XOF, identity-key
derivation, and keyed node hashing. For keyed node hashing, the key is part of
the public oracle input. AES-256 uses a separate ideal cipher. The resulting
models are explicit idealizations of the selected BLAKE3 modes and AES.

In `crypto/transcript.rs`, `Transcript` stores a `blake3::Hasher`. It starts with
derive-key context `Hypercat transcript v1`. Every operation appends a frame

    (tag:u8, label_length:u64, label, payload_length:u64, payload).

Integer lengths are little-endian. The protocol, absorb, field squeeze, byte
squeeze, and fork tags are distinct. Absorption checks that the encoder wrote
exactly its declared payload length. Canonical fixed-width field slices include
their element count. Consequently, the frame sequence is uniquely parseable.

A field squeeze appends its frame and reads `state.finalize_xof()` through
the field's `Random` sampler. A byte squeeze additionally binds the requested
output length. Neither operation replaces `state`. Later challenges therefore
use a different, longer complete input. A fork clones the stream and appends
its own tagged frame. No digest-sized chaining state requires a separate
state-collision argument in the ideal XOF model.

The field type is not encoded by Rust's generic `squeeze<T>` API. The registered
protocol must fix the output type at each label and bind the field/profile in
its parameter identity. The inspected wrapper uses Goldilocks-quadratic
challenges consistently. Its sampler uses rejection sampling for each base
component, giving exactly uniform extension elements from the ideal XOF.

For a fixed complete frame prefix, all inputs for an uninterrupted challenge
block are determined before its outputs. Reading different coordinates in a
different order does not create new tuples. Adaptive prover messages create
new prefixes and are charged as new oracle exposures. Rejection sampling for
OOD points retains each attempt frame, and both accepted points precede both
answers. It implements the specified distinct-point law or a public abort.

Thus epsilon_transcript in `SMALL_WRAPPER_THEOREM.md` is zero in this explicit
ideal-XOF experiment. For concrete BLAKE3, the theorem remains a ROM statement;
collision resistance alone is not sufficient to instantiate it.

## 2. AES tickets bind the immediate prefix

`AesGrindingTranscript::new` absorbs the algorithm identifier
`aes256-transcript-key-feedforward-v1`. `crypto/grinding.rs` derives a 32-byte
key with `squeeze_bytes(challenge_label, 32)`, searches the specified public
ideal-cipher predicate, then absorbs the u64 nonce. The following algebraic
challenge is an XOF query at a longer input containing that nonce.

The key query and challenge query cannot have identical frame strings: their
tags and complete inputs differ. Before either is exposed, their ideal outputs
are independent. Arbitrary early queries are counted by the ticket accounting;
they are not silently excluded. Key-assignment collisions and inverse-cipher
queries retain the losses in `AES_GRINDING_ACCOUNTING.md`.

Verification derives the same key, checks the predicate, and absorbs the same
nonce. The lower-level checker absorbs even an invalid nonce, but all inspected
prefix and query wrappers reject a false return. The honest prover uses the
first acceptable nonce; knowledge soundness allows any acceptable nonce.

## 3. Addressed node mapping and its loss

`merkle/indexed.rs` derives a public 256-bit key from the fixed-width tuple

    (parameter_id:32B, instance_nonce:32B, role:u64, index:u64)

under context `Hypercat indexed Merkle identity v1`. The nonce belongs to the
initial grouped commitment and is propagated into the opening contexts.
It is serialized once. The verifier rejects multiple source commitment groups
in this experimental indexed path, so their nonces are not silently merged.

The node header contains `HCIDX001`, kind, depth, position, payload byte length,
and field byte width. All unused bytes are zero. The canonical payload follows
the 64-byte header and is zero-padded to a 64-byte boundary. The unpadded length
is explicit, so this padding causes no ambiguity. Leaves have kind zero and
depth zero. Internal nodes have kind one and contain ordered child digests.
Their depth and position are verifier-derived. Root compression uses the same
canonical top-node address. Merkle branching is binary; batch size64 only
controls implementation batching.

Prepared keys use the ordinary keyed-BLAKE3 mode. The fixed SIMD implementation
hashes exactly the padded header and payload, including the root flag. Existing
tests compare this encoding with standard keyed BLAKE3. Unbound compression
fails closed. The target leaf sizes are below its 960-byte payload limit.

For the target proof there are nine independently addressed trees: one initial
source, four paired mask trees, three destinations, and one fresh main tree.
Repeated static-mask roots in sumcheck messages are aliases of the same tree,
not independent commitments sharing an address. Source, mask, destination,
and fresh-main roles are distinct; chronological indices distinguish siblings
within a role. The statement is bound by the outer transcript, while the fresh
nonce separates honest instances. A statement digest in every node is therefore
unnecessary for this single-instance privacy argument.

Let J count honest tree identities, I count other identity-derivation queries,
and K_pre count keyed-node queries preceding assignment of the relevant honest
identity key. A conservative additional domain failure bound is

    epsilon_domain <= (I+J)(I+J-1)/2^257 + J K_pre/2^256.

The first term covers identity-key collisions; the second covers guesses of an
as-yet unassigned honest key. For multiple independently sampled proof nonces,
also charge their birthday collision probability. Known public keys require no
secrecy assumption. Conditioned on distinct keys, one keyed hash query names
one tree/node address, so the leaf first-hit bound has no leaf-count factor.

For fixed-oracle extraction, search the query table using the derived key and
exact node header. An arbitrary root with no matching earlier query gets a
default frozen subtree. A later inconsistent valid opening requires either a
hash collision or a fresh preimage of its fixed address-specific digest.
Across adversarial branches, one address may have several frozen digest
targets. The theorem explicitly counts that set, bounded by root exposures
plus twice the number of recorded internal nodes. It does not incorrectly
assign one 2^-256 term to an unlimited number of reused root targets. This
is the extractor in `SMALL_WRAPPER_THEOREM.md`, with epsilon_domain added to its
commitment error. Wrong-role, wrong-depth, noncanonical, and wrong-parameter
queries are not valid node records. The 256-bit binding reserve in the event
ledger comfortably dominates these terms at its stated oracle budget.

## 4. Source-level ticket chronology

The prover/verifier call sites below were inspected together. The shared masked
sumcheck routine absorbs its shape, joint claim, and auxiliary before invoking
the epsilon hook. It absorbs each indexed round wire before invoking the scalar
hook. The verifier repeats the same sequence.

| Ticket family | Count | Material fixed before ticket | Source sites |
| --- | ---: | --- | --- |
| Outer identity block | 1 | Public statement, witness root, early private/static root | `zk_snark.rs`: initial-challenges |
| First outer epsilon | 1 | Joint claim, shape, auxiliary | `mulperm.rs`: first-epsilon |
| First outer scalars | 26 | Current compressed round wire | `mulperm.rs`: first-scalar, `sumcheck/masked.rs` hooks |
| Private common-point batch | 1 | All public/private claims and source commitments | `zk/prover.rs` and `zk/verifier.rs`: private-batch |
| PCS epsilon | 4 | Mask root, shape, joint claim, auxiliary | `zk.rs` and `zk/verifier.rs`: epsilon |
| PCS scalars | 16 | Current compressed round wire | Same: scalar |
| Code-switch constraint batches | 3 | Roots, OOD answers, sampled query positions and authenticated source answers | Same: constraint |
| Terminal gamma | 1 | Fresh roots and fresh claimed evaluation | `zk/base_case.rs`: gamma |
| Source query blocks | 4 | Destination/OOD prefix, or complete terminal reveal | `zk.rs`, `zk/verifier.rs`, `zk/base_case.rs`: query |
| Total | 57 | 28 outer and 29 PCS | |

The initial identity block includes equality coordinates, composition, and
MulPerm alpha. Only deterministic public index-shape frames intervene; no new
prover message does. The private batch samples its four coins before a new
prover message. The final query ticket also covers the later common mask query
tuple: intervening authentication values do not modify the transcript. The
mask query routine derives once and reuses the same row indices for all four
paired roots. There is no independent mask-ticket discount.

The inspected registration uses uniform difficulty30. The optimized per-site
schedule in the Python ledger is a separate cost option and is not represented
as already implemented. No ticket is credited to the second outer sumcheck.

## 5. Base-source entropy and remaining scope

The initial leaf contains 48 independently seeded base-field lanes. After all
queried rows are fixed, each lane admits a perturbation Z_S U, where Z_S
vanishes on those rows. The complete-view coupling cancels its effects in OOD
pads, later mask encodings, and terminal pads. Choose independent perturbations
in two lanes: at an unqueried row they supply |B|^2=|F| possibilities. This is
enough for the compiler's 1/|F| first-hit term. Two spare coefficients in a
single base lane would not give 128 bits to one scalar. The actual width48
source avoids that mistaken inference. Later width-one minimum leaves use F.

The remaining mathematical condition is the accepted capacity list/MCA
hypothesis on the actual occupied-degree subcodes and selected cosets. The
assembled extraction argument also requires the implemented padding, exposure,
and packed-projection predicates. The transcript audit closes its encoding and
prefix obligations; it does not certify a full proof run or substitute a test
for those mathematical premises.
