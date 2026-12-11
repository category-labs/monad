# An addressed random-oracle compiler for the small wrapper

Addressed hashing gives a privacy compiler for the v2 design under its explicit
random-oracle and randomness-expansion models. It removes the need to multiply
a leaf-guessing bound by the number of leaves: an adversarial hash query names
one node. The outer field simulator is established at source level in
`SMALL_WRAPPER_OUTER_AUDIT.md`; the PCS continuation simulator is given below.
Neither argument is replaced by the existing fixed-challenge rank tests.

This report specifies a construction and proof argument. The experimental
indexed Merkle policy implements the addressed node format described below;
the legacy policy retains its bare-value format. Small complete outer proofs
exercise the indexed path. Conformance of the full pinned wrapper remains a
separate check. The soundness/binding argument is separate from privacy.

## 1. Concrete scope and assumptions

Let B be Goldilocks, of order p=2^64-2^32+1, and F its quadratic extension, of
order p^2. The candidate packs the 659 outer private values and 64 independent
sumcheck-mask coefficients into four static lanes. Three dynamic single-lane
groups contain folded source seeds and OOD pads. The static and dynamic groups
use a common domain of size 2^16 and 20 row queries. Each lane has 22 independent
RS seed coefficients. The terminal fresh main leaf width is one. Each main
source lane has its aggregate distinct-row query budget plus two seed
coefficients. Distinct commitments use independent seeds.

Model the following domains as independent interfaces of one programmable
random oracle with injective domain tags:

* Merkle leaves, with 256-bit outputs;
* Merkle internal nodes, with 256-bit outputs;
* transcript/challenge expansion, with the required output length.

The simulator programs only the Merkle interfaces. It runs the transcript
interface normally. AES grinding, if selected, uses the same public ideal-cipher
interface and nonce-search algorithm in both experiments. Its ideal-cipher
security is not inferred from the Merkle random-oracle model.

The ideal analysis samples all masks and seeds independently. For the actual
implementation, add the distinguishing advantage of the randomness expander
and verify that its role/index/generation tuples do not overlap. Rejection
sampling in `algebra/goldilocks.rs` gives exact uniform field elements from an
ideal byte source; quadratic samples consist of two independent base samples.
There is no modular-reduction-bias term for that sampler.

An outer field simulator is required. Precisely, it receives the public
statement and opaque commitment handles, interacts with the actual public
challenge/grinding interfaces, and emits the outer field messages online.
Its distribution must be within epsilon_outer of the honest distribution for
every valid witness. It must not inspect the later PCS encoding seeds or
terminal pads. The simulator may leave the outer private pool unspecified.
The PCS simulator needs only the resulting public common-point claims.

`SMALL_WRAPPER_OUTER_AUDIT.md` supplies this protocol lemma for the inspected
masked MulPerm flow. Its sumcheck bijection makes each compressed round wire
uniform online. The terminal witness masks then make the three witness values
uniform when their shared mask coordinate is non-Boolean. On a Boolean
coordinate, the implementation's abort is public and witness-independent;
the simulator repeats it. Thus epsilon_outer is zero in the ideal field model
when abort is part of the experiment. A successful-proof or retry experiment
must use the same public retry rule on both sides. This source-level argument
is a protocol proof, not a new computational hardness assumption.

## 2. Node identity and honest algorithm

At the beginning of an honest proof, sample a fresh 256-bit instance nonce nu
and bind it with the first commitment before any commitment-dependent
challenge. A caller-guaranteed unique
instance identifier can replace this nonce. If the nonce is serialized, it
costs 32 bytes once per proof. The source of nu must be independent of the
witness and all earlier invocations.

Each tree gets a public identity

    (version, parameter_id, nu, role, chronological_index).

The outer transcript binds the statement before its challenges. The fresh
instance nonce separates tree namespaces across statements, so including a
statement digest in every tree identity is optional rather than a privacy
requirement.

Roles distinguish initial source groups, destination main trees, the static
mask pool, each dynamic pool, and terminal fresh main data. A paired
original/fresh payload is one tree, not two trees sharing a namespace.
Independently committed trees always have distinct identities. Tree dimensions,
field type, lane count, pairing layout, and hash format belong to parameter_id
or another explicit identity field.

Each node is addressed by (tree identity, kind, depth, position). A leaf is
depth zero. An internal node identifies its ordered children by their positions
at the preceding depth. Encode addresses injectively with fixed-width fields
or canonical lengths. Leaf and internal kinds use disjoint domains.

The honest prover computes

    leaf_digest = H_leaf(address, canonical_length_framed_payload),
    node_digest = H_node(address, left_digest, right_digest).

The root is the top node digest. An opening supplies field payloads and sibling
digests in the existing canonical order. The verifier derives all addresses
from the public tree identity and query indices. It rejects invalid dimensions,
noncanonical values, inconsistent duplicate openings, and wrong path positions.

Addresses add no per-opening proof bytes. Equal field values in different
positions are different random-oracle inputs. Equal payloads in different
trees are also different inputs. Public zero padding remains part of its
addressed payload; an entirely public leaf can be computed honestly.

The proof-instance nonce prevents precomputation across otherwise identical
invocations. Parameter identity alone does not provide that separation.
Node addresses must not contain the root itself, which would be circular.

### Implemented v1 hash encoding

The experimental `merkle/indexed.rs` policy prepares one public 256-bit key
per tree with BLAKE3's derive-key context
`Hypercat indexed Merkle identity v1`. Its material is parameter_id (32 bytes),
nonce (32 bytes), role (u64 little-endian), and chronological index (u64
little-endian). The outer transcript separately binds the statement. The
parameter identity binds the field, geometry, and hash profile.

Each node hashes a 64-byte header followed by its payload, padded with zero
bytes to a multiple of 64, using ordinary keyed BLAKE3 with that public key.
Header bytes 0..8 are `HCIDX001`; byte 8 is kind (zero for a leaf, one for an
internal node); bytes 12..16 encode depth as u32; bytes 16..24 encode position
as u64; bytes 24..32 encode the unpadded payload length as u64; and bytes
32..40 encode field-element byte width as u64 (zero for internal nodes).
All integers are little-endian and all unused header bytes are zero. Leaves
use depth zero. Internal payloads are their two ordered 32-byte child digests.
Paired and grouped leaf payloads concatenate the canonical lane encodings.

Thus the practical domain separation uses a hash of the tree identity rather
than its literal bytes in every node header. In the ideal-oracle instantiation,
add the probability of a collision among these identity keys; for J distinct
honest tree identities this is at most J(J-1)/2^257. Malicious identity-key
collisions belong in the same 256-bit hash-collision accounting as binding.
Pre-instance guesses of a future domain key also enter Q_pre. The key is
public domain separation, not a secret MAC key or a curve assumption.

The common wrapper payloads use fixed 16-input SIMD BLAKE3 batches with prepared
key words and no per-node allocations. The implementation supports payloads
up to 960 bytes and rejects larger leaf geometry. Tests compare its batching
against standard keyed BLAKE3 and exercise full, reserved-storage, sparse,
paired, grouped, and mixed-width paths. Existing unindexed policies retain
their original hash inputs and kernels.

## 3. Online simulation of the PCS field messages

The claims and batching weights are public. In particular, the independent
block (u,v,b,c) of `PRIVATE_SOURCE_BATCH.md` is used unchanged. It yields the
joint public relation mu=F_batch(r)+<lambda,a>. The simulator never needs to
publish its two private summands.

The masked-sumcheck endpoint argument in `SMALL_WRAPPER_PRIVACY.md`, Section
3.1, holds for every preceding challenge sequence and every joint claim.
The simulator samples the uniform mask target and then each uniform round
polynomial with the required endpoint sum. This is an online procedure; no
future challenge is guessed or programmed.

At each main or mask-code query, the simulator supplies uniform lane values
subject to previously answered identical rows. The independent seed polynomial
has sufficient interpolation dimension for the complete distinct-row budget.
At an OOD block, independent pad coefficients similarly make the answers
uniform at distinct nonzero points. The actual proof must sample the OOD point
tuple according to its specified order; the simulator follows that order.

Constraint batching and the next masked sumcheck use these public answers.
Repeat through every switch. Fresh sumcheck coefficients remain independent
of auxiliary values; merely placing both in the same static encoding does not
identify their coordinates. The four-lane static packing must preserve that
distinction in its covectors.

At the terminal step, let l be the public joint covector and C the public
claim. Sample d from the image of b -> <l,b>. After obtaining gamma, sample
z uniformly subject to <l,z>=d+gamma C. This is the distribution of the
complete coefficient reveal z=b+gamma v, with b a fresh uniform pad. If l=0,
d=0; no inversion is performed. Query the original coded lanes using their
remaining interpolation randomness and obtain fresh query values from

    E_b(x)=E_z(x)-gamma E_v(x).

The fresh-only main tree has leaf width one, so this step introduces no
additional row exposure. Paired mask trees expose the same original/fresh row.
All seeds, including spare coefficients, are included in the terminal blind.
If the layout mandates zero message-padding coordinates, sample both the pad
and the reveal in the corresponding public linear subspace. Those coordinates
are not independent secrets and must not be counted as masking entropy.

These rules use public data and solve explicit linear systems only. The
sumcheck map is surjective, query matrices have Vandermonde rank, and terminal
sampling is uniform on a public affine space. They therefore define a
witness-independent online field simulator. The outer simulator is composed
before it; no witness distribution or guessed outer private pool is needed.

The honest verifier may select its next field challenge or row from any
function of the public prefix. The corresponding simulator uses that same
function. This is why the PCS argument survives adaptive transcript queries.
The online outer premise must have the analogous scope. Honest-verifier
privacy for only a uniform independent fixed challenge tape would not suffice.

## 4. Conditional entropy at an unopened leaf

Fix the complete ideal field transcript, including its adaptively selected
query rows. For a lane with queried row set S and seed polynomial R, seed
differences preserving all query values have the form

    delta R(X)=Q_S(X)U(X),    Q_S(X)=product_{x in S}(X-x).

There are at least two free coefficients in U. At an unqueried nonzero point
x, x^m Q_S(x) is nonzero. Changing the constant coefficient of U therefore
spans the entire lane field at x. To see why this freedom survives the whole
continuation, perturb an old source seed polynomial by this difference. Its
queried values stay fixed. Translate the next OOD pads to cancel the seed
difference at all OOD points, using their invertible pad matrix. Both the
main query answers and the OOD answers stay fixed, so the switch auxiliary
covector has zero inner product with the changed auxiliary message. Every
sumcheck joint claim and mask can stay fixed. Translate that auxiliary
group's own independent encoding seeds to preserve its mask-code query values.
Finally translate terminal pads by minus gamma times the changed carried
vector. Each operation is an invertible affine translation on uniform
randomness. Independent active source lanes give independent directions.

The static group's seeds never enter earlier outer or sumcheck messages.
They are therefore an especially direct instance of this argument. The
dynamic groups' own encoding seeds likewise never enter earlier messages.
Their message coefficients may be correlated with old sources without
affecting their fresh encoding-seed directions.

For a paired leaf, its original projection is uniform in F^W. Its fresh
projection is fixed from that projection and public z. Thus the paired
payload's min-entropy is W log2|F|, not twice that quantity. Gamma=0 does not
affect original-projection entropy.

For gamma!=0, the terminal fresh main leaf is an invertible affine function
of the folded original source leaf. A nonzero fold weight exists because
the multilinear fold weights sum to one. The source has full extension-field
seeds, so one active lane supplies the required full-field direction. For
gamma=0, use the view immediately before the public coefficient reveal:
fresh encoding seeds are independent of the fresh claim, whose covector is
zero on seed coordinates. They supply the same entropy until the simulator
materializes that public tree. No hidden-entropy claim is made after its
coefficients become public.

For the concrete candidate, the minimum hidden-leaf entropy is log2|F|, from
the dynamic single-lane trees and terminal fresh main tree. The static tree
has at least 4 log2|F|. Later main leaves contain 16 extension lanes. Initial
grouped main leaves contain 48 base lanes. Zero padding does not increase
these counts. Initial base-field data and encoding remain base-field data;
the argument does not require nonnative arithmetic or doubling source bytes.

This conditional-rank argument must be checked against the final executable
layout, including all source leaf expansion and all opening reuse. Source
leaf widths larger than a queried fiber can reveal neighboring rows, just as
the old terminal fresh tree did. The target G=A=16 source layout has one row
per fiber; generic APIs require a separate guard or a larger exposure budget.

## 5. Lazy Merkle simulator

The simulator maintains a random-oracle table and a dictionary keyed by node
address, never by digest value. A dictionary entry contains a randomly sampled
256-bit label and, when known, its hash input.

**Commit.** Allocate the root address, sample its label, and send that label.
Other node labels are allocated lazily. The simulator does not select a
private codeword and does not need the witness to issue a handle.

**Open a leaf.** Obtain its field payload from the online field simulator.
Allocate labels for its path and sibling nodes. Program the leaf query to
return its assigned label. At each path node, program the ordered child-label
query to return the assigned parent label. Return the payload and siblings.
Repeated requests use the same dictionary entries and field answers.

**External hash query.** Use the ordinary random-oracle table. Return its
existing answer, or sample and record a fresh 256-bit answer. If a later
programming operation finds that its input already had a different answer,
the simulator signals failure. Such a query is a prior hit on an honest hidden
node input. A preexisting identical answer is harmless.

**Public payload.** If the protocol makes a formerly hidden complete tree
public, materialize and program it before sending that public message. This
includes a fresh-only tree when gamma=0: the revealed coefficients equal its
pad. Its root was already assigned, so compute its addressed inputs and
program their assigned outputs, rather than replacing the root. The work is
linear in the tree size on this branch, no more than constructing that tree
honestly. Before the reveal, its fresh encoding seeds supplied the required
entropy. The simulator does not abort merely because gamma=0.

Constant leaves whose payloads are public from initialization are handled
before the root is sent. The honest and simulated algorithms use the same
addresses for these leaves. Their hashes are ordinary public computations,
not hidden commitments.

On the event that no external query anticipated a hidden input, every
programmed output was an independent unused random-oracle value. The honest
and simulated oracle transcripts are identically distributed under the
field-message coupling. Distinct node addresses prevent coincident leaf
values or repeated subtrees from creating unintended common hash inputs.

No digest-collision abort is needed for this privacy coupling. Independent
random labels may coincide, exactly as independent random-oracle outputs do.
Keeping the dictionary keyed by address is essential: indexing simulator
state by digest would introduce a false aliasing event.

## 6. Privacy loss and oracle-query accounting

Let Q_leaf be the number of external addressed leaf queries after the fresh
instance identity is known. Let Q_node count external addressed internal-node
queries. Queries whose payload is already public are answered consistently
and are not bad events. Each remaining query names one hidden node.

In the ideal simulation, the external oracle record and all node labels are
witness-independent public randomness. For a fixed such record, the affine
coupling of Section 4 preserves that record and the field transcript. A guess
at a hidden leaf payload therefore succeeds with probability at most 1/|F|
for the narrowest candidate tree. An internal-node guess must predict at least
one still-hidden independent 256-bit child label, so its probability is at
most 2^-256. A union bound on the first conflicting query gives

    epsilon_program <= Q_leaf/|F| + Q_node/2^256.

Equivalently one can keep separate Q_leaf,u budgets and entropy h_u for each
address, summing Q_leaf,u * 2^(-h_u). There is no multiplier for the number of
leaves: one oracle query contains one exact node address. A query may test a
candidate value at many addresses only by spending one query per address.

This bound is obtained in the ideal simulation and transferred by the
identical-until-failure coupling. It should not be justified by asserting that
a failed guess leaves the real posterior unchanged. The real posterior does
exclude that guess. The ideal-game coupling avoids that invalid conditioning
step.

Let Q_pre count prior queries made before nu was sampled. Their correctly
guessing its 256-bit identity contributes at most Q_pre/2^256. Across M honest
proof instances, nonce collisions contribute at most M(M-1)/2^257. Sum the
per-instance query terms or charge all queries to a total budget. If callers
guarantee unique instance identities, the nonce-collision term disappears;
predictable identities still require the precommitment-query analysis using
payload/child-label entropy.

For one honest proof, under the online outer and complete-rank premises,

    Adv_ZK <= epsilon_outer + epsilon_DRBG + epsilon_identity
              + Q_leaf/|F| + (Q_node+Q_pre)/2^256.

Here epsilon_identity includes proof-nonce collisions across the experiment
and collisions in the implemented public tree-key derivation. It is zero for
the abstract injective-address interface with guaranteed unique instance IDs.

This is a concrete classical programmable-ROM privacy bound. Since
log2|F|=2 log2(2^64-2^32+1), the narrowest-leaf work coefficient is approximately
128 bits. At Q_leaf=2^100 the term is approximately 2^-28; do not call that
a 128-bit statistical error. The final system ledger must use the same query
budget convention as its soundness and ideal-cipher analysis.

The transcript simulator makes actual challenge-oracle queries. It does not
program Fiat-Shamir challenges or choose a grinding nonce with a different
law. A cached challenge response is used as returned. Grinding time contributes
to simulation runtime; applying the honest public nonce-search procedure
preserves its distribution. If an outer simulation instead requires challenge
programming or rewinding, its separate epsilon_outer and runtime analysis must
account for that change.

## 7. Binding is a separate gate

The addressed Merkle scheme is binding under collision resistance of its
256-bit random-oracle outputs and canonical tree encoding. Two inconsistent
openings for one root yield either inconsistent structure rejected by the
verifier or two different inputs with the same hash output. The standard
classical birthday bound is of order Q_total^2/2^256, where Q_total includes
the oracle calls counted by the binding reduction.

Privacy's leaf-guess term and binding's birthday term are different events.
A 256-bit output gives approximately 128-bit generic collision work, not
256-bit collision security. Root labels coinciding in the privacy simulation
are permitted; exploiting such a coincidence to open inconsistently belongs
in the binding/soundness experiment.

The compiler does not make an arbitrary word a low-degree codeword. Capacity,
list selection, source batching, folding, and grinding soundness remain the
IOP analysis's responsibility.

Section 2 of `SMALL_WRAPPER_THEOREM.md` supplies the additional fixed-word
extractor needed by that soundness analysis. At root commitment it follows
correctly addressed hash-table entries and fills unresolved subtrees with a
fixed default word. A later opening that changes an unresolved subtree requires
a late preimage hit at that subtree's address, or a hash collision. The bound
includes both events; binding alone would not establish this chronology.

## 8. Remaining executable and proof gates

The v2 node format, nonce, addressed leaf/internal hashing, and strict verifier
encoding are implemented in the experimental path. The full pinned fixture
must still demonstrate conformance. The actual layout must preserve the
conditional-rank premise, including FG=1, aggregate query budgets, two spare
coefficients, independent lanes, unused terminal pads, and fresh randomness
roles. Small full-view regression tests should exercise the same interfaces.

The outer-field source audit and the continuation simulator discharge the
online simulation premise for the specified flow. The implementation must
still match their public abort rules, randomness ownership, and exact layouts.
No new list-decoding hypothesis or idealized hiding commitment assumption is
needed for this privacy step. The soundness compiler and its extraction/list
premises remain separate obligations. If later code violates an outer-field
premise, repair those field messages rather than adding Merkle entropy.

## 9. Indexed implementation conformance review

The experimental packed path uses the following physical trees. The index is
part of the public tree identity; an entry describes one tree, even when its
paired payload contains both original and fresh values.

| Physical tree | Role | Index |
| --- | ---: | ---: |
| Initial grouped witness | 1 | 0 |
| Static paired mask pool | 2 | 0 |
| Dynamic paired switch masks | 2 | 2, 4, 6 |
| Destination main words | 3 | 0, 1, 2 |
| Terminal fresh main word | 4 | 0 |

The source commitment creates the nonce from a separate 256-bit derivation of
the commitment workspace's master seed, generation and invocation. It stores
that nonce in the grouped commitment. Precommitment preparation propagates it
to the reduction and base-case workspaces. The verifier obtains it from the
single grouped witness commitment and uses it for every physical tree above.
The prover rejects a precommitment/source-state nonce mismatch. Logical static
sumcheck groups alias the physical static root only after equality checks.

The indexed Goldilocks outer codec uses distinct HZI1--HZI4 format tags and a
68-byte grouped commitment: root, count and nonce. The legacy format remains
36 bytes. Parameter-derived decoding rejects a nonce/layout mismatch. The
grouped commitment's transcript absorption includes its nonce. Neither the
decoder nor verifier accepts an indexed profile with a legacy hash policy.

The implementation review identified one unsupported generic geometry:
G>A would reveal more than one RS row per source leaf without increasing the
seed budget. Indexed derivation now rejects G!=A. The pinned profile has
G=A=16 and FG=1. It also requires packed static masks, independent terminal
commitments, one grouped source and one opening per source commitment.

The Merkle regression suite passes 33 tests, including comparison with standard
keyed BLAKE3, exact identity/depth/position separation, sparse verification,
paired/grouped layouts, reserved storage and fail-closed unbound policies.
The adapter's full-geometry test checks the actual main degrees and seed
counts, the 724-coordinate static pool, dynamic lengths 31/17/13, common
2^16 mask domains, 20 mask queries, and 29 allocated PCS ticket slots. Its
parameter-derived fixed PCS payload is 20,856 bytes and its empty canonical
encoding is 21,187 bytes. These tests establish layout conformance, not an
emitted proof for the complete 2^24-row relation.
