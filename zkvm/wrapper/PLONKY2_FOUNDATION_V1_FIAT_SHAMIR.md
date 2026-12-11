# F5: frozen words and adaptive Fiat–Shamir accounting

This note supplies the commitment and oracle interface required by
[F2](PLONKY2_FOUNDATION_V1_AFFINE.md),
[F3](PLONKY2_FOUNDATION_V1_ALGEBRA.md), and
[F4](PLONKY2_FOUNDATION_V1_ACCEPTANCE.md). It proves a straight-line,
oracle-log extraction statement for the pinned affine, derived-fixed
protocol in the **classical random-oracle model**. It changes no protocol
step or parameter. It does not prove security of concrete Keccak without
that model, quantum-oracle security, zero knowledge, or ZisK correspondence.

The general need for adaptive, round-by-round accounting is established in
[Block et al., *Fiat–Shamir Security of FRI and Related SNARKs*](https://eprint.iacr.org/2023/1071).
We do not import its protocol-specific constants or assert that its theorem
automatically covers this implementation. The log extractor and finite
accounting below are given explicitly for the pinned encodings.

## 1. Experiment and budgets

Fix one well-formed immutable registration as required by F3. The registration
selects `Batching::Affine`, `FixedColumns::Derived`, the domains and degrees,
the gate relation, and the public-input arity. It is trusted input, not an
adversarial key selected merely by a digest. Let s be the number of folds,
b_i their bit sizes, t the query count, w the work bits, and L=log_2(N).
Use q, Q, A_B, Lambda, J, Delta and the finite errors defined in F2–F4.

Model every external Keccak evaluation as a call to one function
H:{0,1}*->{0,1}^{256} sampled as a classical random oracle. Both Keccak
libraries used by the implementation instantiate this same interface.
Merkle digests are the first 200 output bits. Input type tags separate
Merkle, registration, field-challenge, work, and query roles. The concrete
in-circuit/public-input Poseidon function is not this oracle.

An adaptive classical producer A receives the registration, makes oracle
queries, and outputs a statement x and a packet. The experiment invokes
the native verifier on that statement and packet. The extractor observes
the producer's oracle calls and the final verifier's calls, including their
inputs and responses. Its own list decoding and word recovery make no
Merkle queries. It does not rewind A or guess its internal randomness.
Nonce choices, speculative queries, aborted attempts, and discarded packets
are unrestricted within the following prior deterministic budgets:

* M bounds fresh, canonically typed Merkle evaluations at valid positions
  of this registration's per-proof trees, across all nonces and attempts.
* U_perm, U_comb, U_deep, U_batch, and U_i bound activated field groups of
  each type, including one type for each fold i.
* U_trial bounds activated work/query groups. Repeated calls to a group
  count once; partial inspection counts even if no packet is output.

Write G=U_perm+U_comb+U_deep+U_batch+sum_i U_i+U_trial. All budgets include
final verification and any auxiliary oracle activity visible to A. They
are not the observed counts after conditioning on a successful output.
If only a total actual raw-call cap R is available, each group activation
can be charged to one call, so the sum of actual activations is at most R.
Conservative per-type bounds U_r<=R are also valid. No concrete choice of
these adversary budgets is approved here; that belongs to F7.

## 2. Positions, oracle inputs, and frozen words

A Merkle position is (registration namespace, nonce, tree ID, level, index).
Level zero denotes a leaf. The valid shape is fixed by the registration
and tree ID:

| Tree ID | Payload / authenticated width in F words | Leaf count |
| --- | --- | --- |
| 1 | 135 wires + 4 salts = 139 | N |
| 2 | 10 accumulator coordinates + 4 salts = 14 | N |
| 3 | 18 quotient chunks + 2 mask coordinates + 4 salts = 24 | N |
| 4+i | r_i extension values = 2r_i words, without salts | v_{i+1} |

The 3+s roots are per-proof commitments. Fixed columns are evaluated from
the immutable coefficient key and have no commitment in this mode.

`hash.rs` prefixes a leaf or node with the fixed profile bytes, a type
byte (0 or 1), the 32-byte namespace, 32-byte nonce, and 4-byte tree ID.
A leaf then encodes its 8-byte width, 8-byte index, and canonical 8-byte
field words. A node instead encodes its 8-byte level, 8-byte index, and
two 25-byte child digests. Thus a valid node names two specific child
positions, and a valid leaf has an unambiguous row/block interpretation.
All integers here are little endian. Byte decoding rejects field words
outside [0,q); hash serialization of structured fields is canonical.

The extractor maintains a table of previously evaluated canonical Merkle
inputs, indexed by position and output digest. It also records **targets**:

1. Before answering a fresh canonical node input, record each child digest
   at that child's position.
2. Before revealing any response from a newly activated challenge or trial
   group, record all root digests literally present in its prefix at their
   registered root positions. This includes speculative later-round prefixes.

At the first root reference in step 2, freeze that root's word. Decode it
from the current table: look for a preimage at the root position, follow
its children, and read valid leaves. If a preimage is missing, fill that
subtree's positions with canonical zero rows/blocks. Discard salts only
after interpreting the complete leaf. Choose a deterministic preimage if
more than one exists. Cache the resulting word by position and root digest;
every later use of that same root uses exactly this cached word.
Expand FRI blocks into their r_i extension values and use the registered
bit-reversed domain order from F4 to obtain the function G_i on D_i.

This is a conceptual extractor, not a change to the prover or verifier.
Subtree heights strictly decrease, so decoding terminates. The table and
fixed dummy rule define the word even when a root was only guessed or
commits an incomplete tree. Freezing all roots in a speculative prefix is
permitted: none of the new group's random responses has been revealed yet.

## 3. Why later openings agree with frozen words

Let T bound the number of distinct positioned targets. The construction
above gives the conservative bound

\[
 T\le 2M+(3+s)G.                                       \tag{1}
\]

Define Bad_M as the union of these events:

* Two distinct canonical inputs at the same position have the same
  200-bit digest.
* A fresh canonical Merkle response equals a digest that was already
  recorded as a target at that same position before the response.

At a fresh query its position, input, prior responses, and named targets
are fixed. Its 200-bit response is uniform. An unconditional union bound,
using the prior caps M,T, gives

\[
 \Pr[\mathrm{Bad}_M]
 \le\epsilon_M:={\binom M2+MT\over 2^{200}}.             \tag{2}
\]

It is safe to replace the numerator by the larger expression using (1).
The collision term is conservative because it also counts pairs at
different positions. Repeated evaluations reuse an existing answer and
do not create fresh chances. Targets are recorded **before** answering the
query that contains them. No argument conditions a fresh hash on the
absence of future bad events.

Outside Bad_M, any accepted authenticated row/block equals its frozen word
value. Follow the verified path downward from its frozen root. If the
decoder knew a preimage there, a different preimage used by verification
would be a same-position collision. The decoder and verifier must therefore
select the same children. If the decoder first encountered a missing
preimage, that digest had already been named: either as the root just
frozen, or as a child in a previously logged parent input. A preimage used
later by verification would have to be newly evaluated after that target
was named, or it would already have been in the table at freezing. The
new-evaluation case is the second event of Bad_M. This is a contradiction.

The argument applies to the complete leaf hashed after the compact codec
reconstructs an omitted slot. A reconstructed value cannot evade binding:
the verifier authenticates the full reconstructed block. Shared frontier
nodes and duplicate query positions only reuse the same inputs.

Consequently, on one global good event, every accepted proof uses the same
frozen raw and FRI words at every challenge prefix and query. The extractor
need not prove that every dummy-filled word is itself a fully valid Merkle
tree. It only needs all subsequently accepted openings to agree with it.

## 4. Canonical prefixes and challenge groups

`Transcript` begins with registration digest, nonce, public-input count,
and the canonical public-input vector. Every appended record has a 4-byte
tag, 1-byte representation kind, 8-byte count, and its payload. Kind 0
counts bytes; kind 1 counts 8-byte field words. These encodings are parsed
with the fixed registration's expected lengths and record order.

The tagged oracle input for any transcript role contains the literal
prefix and its 8-byte length, not a digest of that prefix. Field addresses
then include role, challenge ordinal, coordinate, and rejection counters.
Extension addresses also include a DEEP-candidate index (zero outside
DEEP). All tags, counters, coordinate ranges, and field encodings must
match the native grammar. Noncanonical addresses receive ordinary random
responses but cannot be reached by an accepted verification.

For clarity, the complete record grammar after the initial registration,
nonce and statement header is listed below. A field count counts base-field
coordinates, including two for each extension element. Truncating this
sequence immediately before the relevant draw determines its group prefix.

| Record | Tag | Kind / count |
| --- | --- | --- |
| Wire root | 1 | bytes / 25 |
| beta, then gamma | 1100, 1100 | fields / 2 each |
| Accumulator root | 2 | bytes / 25 |
| alpha_0,alpha_1 | 1101 | fields / 2 |
| Quotient/mask root | 3 | bytes / 25 |
| zeta | 1102 | fields / 2 |
| All opening claims | 4 | fields / 2(c+202) |
| Nine batch triples and mask pair | 1103 | fields / 58 |
| Round-i FRI root, then its fold vector | 5, 1104 | bytes / 25, then fields / 6b_i |
| Final coefficients | 6 | fields / 2d_s |
| Work index | 7 | bytes / 8 |

Here c is the registered number of constant/selector columns. The round-i
pair is repeated in order for i=0,...,s-1. Derived fixed opening values are
still present in this transcript even though the byte codec omits their
transmission. The initial statement count must equal the registered arity.

The group identities and product distributions are:

| Group | Prefix / normalization | Output on nonabort |
| --- | --- | --- |
| Permutation | Prefix through wire root; remove the appended beta record from a gamma address | beta,gamma in K² |
| Scalar combination | Prefix through accumulator root, including literal beta,gamma | alpha_0,alpha_1 in F² |
| DEEP | Prefix through quotient root; ignore candidate and coordinate rejection counters in the group key | zeta in K minus (H union D) |
| Batch | Prefix through opening claims, including literal zeta | 29 independent K values: nine triples and one pair |
| Fold i | Prefix through that round's FRI root | 3b_i independent K values |
| Trial | Prefix through final coefficients, together with work index j; remove the final work record from query prefixes | One work response and t independent query responses |

All roots named in a group are frozen before generating its new responses.
At the first actual query to **any** member, activate the group. Privately
sample the as-yet-unqueried canonical oracle inputs needed to run its native
sampler, and cache their answers. Reveal only the requested raw response.
If that request names an unused candidate/rejection branch, also answer
that requested address with its own independent cached-or-fresh response.
Later calls reveal the same cache. Private sampling is bookkeeping for
the proof, not extra information revealed to A.

For permutation, a speculative gamma request contains a purported beta.
First sample the actual beta under the normalized group prefix. Then sample
gamma at the subprefix containing that actual beta. If the requested gamma
address contains another beta, its response is independent and cannot be
selected by verification for this group. Any earlier request at either a
beta address or **any** such gamma branch would already have activated the
same normalized group. Thus neither selected output was previously exposed
when activation occurred.

For DEEP, include all permitted candidate and field-rejection branches in
one group key. For batch and folds, all coordinates are sampled at one
literal prefix with no intervening prover messages. Batch ordinals are
0,...,28; fold-i ordinals are 32i+3j+k for j<b_i, k<3. They are distinct
within the group, and round prefixes distinguish different groups.

For trials, the appended work record has 21 bytes: tag 7, kind 0, count 8,
and j. Removing it recovers the unique pre-work prefix. Work and query
hashes have distinct type bytes 5 and 6. The ordinal and domain bit length
separate the t query addresses. A valid work index satisfies j<128*2^w.
This limit applies separately to each prefix.

Distinct canonical groups have disjoint raw addresses. Sampling unseen
entries early and retaining them gives exactly ordinary lazy-sampled RO
answers: every newly assigned raw value is uniform independent of the
previous assignments. Addresses selected using an earlier sampled value,
such as the gamma branch, remain fresh by the group construction. No
programming or computational indistinguishability step is used here.

## 5. Bounded rejection preserves the required field laws

Put rho=(2^64-q)/2^64. Each base-coordinate sampler examines at most eight
independent 64-bit words and selects the first below q, or aborts. For
every a in F its output probability is

\[
 \Pr[\mathrm{out}=a]
   =\sum_{j=0}^{7}\rho^j2^{-64}=(1-\rho^8)/q.           \tag{3}
\]

The nonabort output is uniform, and the abort probability is independent
of which field value would be selected. Independent coordinate samplers
therefore give the claimed uniform product law conditional on all completing.
This applies to the selected beta/gamma branches as well as simultaneous
base/extension vectors. A field-coordinate exhaustion rejects verification.

Let S=K minus (H union D), eta=(n+N)/Q, and c=(1-rho^8)^2. A DEEP
candidate is uniform in K with total output mass c; coordinate exhaustion
aborts the whole DEEP sampler. It continues only after a completed candidate
outside S. For every a in S, the probability of selecting a in at most
eight candidates is

\[
 \Pr[\mathrm{out}=a]={c\over Q}\sum_{j=0}^{7}(c\eta)^j. \tag{4}
\]

This is constant over S. Thus the output conditional on nonabort is exactly
the distribution F3 requires. Equations (3)–(4) prove subprobability laws:
for any exceptional subset of relative measure epsilon, the probability
of a nonabort output in it is at most epsilon. Abort events cannot produce
accepted proofs, so no additive rejection-bias penalty is required for
this soundness bound. Their probabilities still belong in completeness
and ZK analysis. We never condition a bound on eventual proof acceptance.

## 6. Applying F2–F4 under adaptive queries

For each activated field group define the corresponding bad predicate
using its frozen words and its literal earlier challenge claims. Those
objects are fixed before any response of the group is exposed. F3's
permutation, scalar-combination, and DEEP bounds hold conditional on every
such history. F2's batch/fold bounds hold likewise. Within a batch or fold,
the pre-sampled product vector can be revealed conceptually in forward
level order, exactly as F2 proves. A producer's chosen request order does
not change the vector's product law.

A later speculative prefix may contain earlier challenge values that have
not yet been sampled, or that will prove incorrect. Treat them as fixed
literal constants for its own group's bad predicate. No earlier oracle
query is needed to interpret them. Admit only semantically defined prefixes
for the given lemma, including zeta outside H union D when divided
differences are used. An accepted verification necessarily satisfies these
conditions and recomputes every earlier challenge. Its prefixes therefore
use the actual group outputs. Prefixes with inconsistent earlier values
cannot remove a bad event from the accepted execution's accounting.

For trials, freezing all roots and using the literal preceding challenges
fixes the complete F4 path predicate before the first trial response is
revealed. The work response and all t query responses are independent and
fresh at that point. F4 therefore bounds a successful low-agreement trial
by delta_trial=2^{-w}tau_s^t, even if queries are requested before work or
only some responses are ever inspected.

Number each type's groups in activation order. Conditional on the history
before a slot activates, its bad event has probability at most that type's
coefficient. Assign an empty event to an unused slot. Taking expectations
and summing over the prior caps U_r proves the adaptive union bound. In
particular, one must not condition on the group selected for the final
packet, multiply field errors by a work factor, or omit discarded trials.

The frozen-word lemma is a deterministic implication on the complement of
Bad_M. The group probabilities above are instead proved **unconditionally**
for the extractor's always-defined frozen words, which include dummy-filled
words even on Bad_M. Thus we never assume fresh field outputs remain
uniform after conditioning on a future Merkle good event.

## 7. Extraction and the resulting bound

After an accepting verification, retrieve the frozen initial raw words.
Enumerate their joint F-polynomial lists at degree at most d_0-11 and
agreement at least A_B. F3 gives the polynomial-time enumeration by
coordinate list decoding and support intersection. Keep candidates with
the registered fixed columns and all claimed raw/shifted evaluations.
Evaluate their wires on H and check the gate and copy relation. Return an
assignment with the specified public-target vector x when one is found.

On the complement of Bad_M and all activated F2/F3 bad events, consider
the accepted trial. If its passing-path fraction is at least tau_s, F4
provides a compatible tuple, and F3 makes it a gate/copy assignment with
the correct public-input digest. That candidate appears in the enumerated
list. If its projected public-target vector differs from x, it supplies
the concrete fixed-arity Poseidon collision of F3. If the path fraction is
below tau_s, the accepted packet realizes a low-agreement trial event.

For the trusted registered relation, the straight-line extractor therefore
satisfies

\[
\begin{split}
\Pr[\mathrm{accept}\land\mathrm{extraction\ fails}]
\le{}&\epsilon_M+\epsilon_{PI}
 +U_{\rm perm}\epsilon_{\rm perm}
 +U_{\rm comb}\epsilon_{\rm comb}
 +U_{\rm deep}\epsilon_{\rm deep}\\
 &+U_{\rm batch}\epsilon_B
 +\sum_{i=0}^{s-1}U_i\epsilon_i
 +U_{\rm trial}\,2^{-w}\tau_s^t.                       \tag{5}
\end{split}
\]

The right-hand side may be clipped at one. The three F3 coefficients
retain Lambda*74n/Q, Lambda*min(1,(J-1)/q)^2, and
Lambda*min(1,Delta/(Q-n-N)), with Delta=max(9(d_0-11),8n+d_0-11).
The F2 coefficients are its finite per-group sums, not asymptotic substitutes.
Epsilon_PI is the collision/second-preimage reduction for the concrete
public-input hash at the extractor's resulting resource budget. It is not
absorbed into the external RO term.

The extractor has expected polynomial time in the expanded domains,
registration size, producer/runtime and oracle log, and finite decoding
parameters. Its log/frozen-word processing is deterministic; expected time
can enter through polynomial factorization during list decoding. A hard
time cap requires an explicit additional timeout term. These resource
requirements are part of the claim, not an assertion that extraction is a
fast native operation. No executable witness extractor is implemented here.

## 8. Source-based call caps and corrected draft constants

Let B=sum_i b_i. The native field sampler has the following worst-case
raw calls in one verification, counting eight trials per base coordinate:

| Group | Base-coordinate sampler invocations | Maximum raw calls |
| --- | --- | --- |
| Permutation | 4 | 32 |
| Scalar combinations | 2 | 16 |
| DEEP | 16 | 128 |
| Affine batch | 58 | 464 |
| All affine folds | 6B | 48B |
| Total | 80+6B | 640+48B |

Work verification and the t queries add at most 1+t calls. They do not
run the honest prover's grinding loop. Every producer grinding call belongs
to A's budget separately. For structured verification, authentication has
the conservative cap

\[
 C_{auth}=t\left(3(1+L)+\sum_{i=0}^{s-1}(1+\log_2v_{i+1})\right). \tag{6}
\]

For byte verification use 2C_auth, covering both frontier decoding and
`verify_prepared` without relying on duplicate-call savings. A decoding
frontier combines at most t active branches at each height; it cannot
exceed the corresponding full-path cap. These are upper bounds on actual
calls, hence also on fresh canonical Merkle evaluations. Registration
construction is outside this one-verification cap; any exposed setup work
must be included separately in total budgets. Trusted setup uses a
separate registration role, so it does not pre-expose challenge addresses.

For the unchanged saved example, s=2, B=7, L=24, t=13, and w=32.
The field cap is 976, C_auth=1482, and conservative total verification
caps are 2472 (structured) and 3954 (bytes). There are 3+s=5 roots for
this particular example, but the theorem uses 3+s for arbitrary supported
schedules. The older draft's fixed 224 field-call cap applies neither to
the affine batch nor to its vector folds; it is not used here.

Private pre-sampling in the reduction does not expose more calls to A and
does not increase M. It fills only field/work/query entries. Per activation
its cost is bounded by the table's native sampler cap plus a requested
off-path response if needed. Later off-path requests incur their own actual
query costs. Thus the reduction's simulation overhead is polynomial and
must be included when instantiating epsilon_PI or a concrete time budget.

## 9. Correspondence and remaining gaps

The argument was checked against the 221-file
[source manifest](results/plonky2-foundation-v1-source.json):

* `terminal_zk/hash.rs`: positioned leaf/node encodings and 25-byte digests;
  literal transcript framing; field rejection; work limit; query sampling.
* `terminal_zk/mod.rs`: challenge roles and append order; beta-dependent
  gamma prefix; affine coordinate ordinals; DEEP domain checks; exact
  vector lengths; immutable derived-fixed evaluation; structured and byte
  verifier entry points.
* `terminal_zk/codec.rs`: canonical field parsing, frontier authentication,
  reconstruction of omitted slots, and repeated-query consistency.
* `terminal_zk/fri.rs` and `affine.rs`: the authenticated word layout and
  F4 path equations, already mapped in F2/F4.

The [checker](tools/check_foundation_fiat_shamir_f5.py) verifies the budget
arithmetic, finite sampler identities, encoding/group separation examples,
and source hashes. Its [certificate](results/plonky2-foundation-v1-fiat-shamir-certificate.json)
is supporting evidence for the written proof, not machine-checked soundness.
The checker does not generate adversarial proofs or recover private witnesses.

F5 is closed in the stated classical-ROM experiment for one trusted,
well-formed registration. The frozen-word and fresh-group interfaces are
proved here rather than assumed from F4. Explicit remaining limitations are:

* The ROM idealization is an assumption about instantiating the external
  oracle with Keccak, not a theorem about concrete Keccak.
* Exact public inputs retain the separate Poseidon binding premise from F3.
* Loading/authenticating a registration by a digest, arbitrary custom gate
  semantics, and source-relation projection are not proved by this theorem.
* F6 must still establish joint ZK and account for its own programming and
  failure events. No oracle programming was used in this soundness proof.
* F7 must set concrete adversary/resource caps and combine completeness,
  knowledge soundness, and ZK. No concrete security level is certified here.
* F8 retains complete implementation correspondence, and F9 retains the
  direct ZisK application. This note checks the specific F5 source paths;
  it is not a whole-code formal verification or a recursive theorem.

Next: close F6's joint simulation under the frozen architecture, before
selecting a final parameter/security claim in F7.
