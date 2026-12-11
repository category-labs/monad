# Conditional theorem for the small wrapper candidate

The assembled audit found a missing outer cost. Before the outer challenges,
the source root fixes a received word, not one decoded witness polynomial.
The outer argument must account for selection from the source and private-pool
lists. The inherited 117.89-bit outer term does not do so.

The repaired candidate uses a larger initial agreement slack, one additional
source query, and 28 outer tickets. Its complete compact submission has an
expected size of **115,136.59 bytes** and a deterministic maximum of
**118,760 bytes / 115.98 KiB**. Both include the 32-byte instance nonce,
60-byte submission header, and 209-byte statement. `SMALL_WRAPPER_WIRE_BOUND.md`
derives the maximum without assuming favorable query collisions.
The modeled combined query coefficient is **102.20 bits** under the optimized
schedule. No proof of this complete candidate has been emitted; implementation
conformance remains a requirement of the theorem below.

## 1. Concrete protocol and models

Let B be Goldilocks, with p=2^64-2^32+1, and let F be its quadratic extension.
Write Q=|F|=p^2 and N=2^128. The public relation is the pinned width-three,
degree-three wrapper relation on 2^24 rows, with its public permutation index.

The protocol is the following specified modification of the existing backend:

1. Commit the three base-field sources and the static mask container before
   the outer protocol. The static container has four lanes of 181 message
   coordinates, containing 659 outer private values and 64 independent future
   sumcheck-mask coefficients, plus one padding coordinate.
2. Run the fully masked outer protocol, using the candidate-aware ticket
   schedule in Section 3. Keep future PCS masks unread during this protocol.
3. Batch its five common-point claims with the four-coin weights (u,v,1,b,c),
   then enter WHIR directly with its private auxiliary carry. Do not perform
   the old general opening reduction or use outer private values as new masks.
4. Retain three dynamically committed switch masks. All mask lanes use the
   same 2^16-row domain and one common 20-query tuple at the terminal opening.
   Their message lengths are 181,31,17,13 and lane widths 4,1,1,1. Every lane
   has 22 independent seed coefficients; actual strict degrees are 203,53,39,35.
5. Draw each two-point OOD tuple before either answer. Place each ticket at
   the prefix specified by its event, after all prover-controlled inputs to
   that challenge. Use one-position terminal fresh-main leaves and one joint
   terminal masked claim.
6. Use canonical, addressed Merkle hashing, a fresh 256-bit proof-instance
   nonce, independent random tapes, and the exact encoding/layout predicates
   specified by the new registration.

The main-code parameters are:

| Stage | Row count | Strict degree | Agreement | Source queries |
| --- | ---: | ---: | ---: | ---: |
| 0 | 2^23 | 1,048,605 | degree/rows + 0.01 | 27 |
| 1 | 2^22 | 65,551 | 0.016 | 13 |
| 2 | 2^21 | 4,107 | 0.0021 | 9 |
| 3 | 2^20 | 266 | 0.0006 | 8 |

Initial lanes retain query_count+2 base-field seeds; later source lanes retain
query_count+2 extension-field seeds. Main coset shifts are verified 64th powers
in B, permitting the explicit lifted domains of SMALL_WRAPPER_SOUNDNESS.md.
The initial source list uses padded width 64; subsequent main folds use width 16.

The cryptographic experiment is classical. Merkle hashing and transcript
outputs have injectively separated random-oracle domains. Transcript field
sampling is exactly uniform, with the specified exclusion/rejection rules.
AES-256 grinding uses the independent ideal-cipher model and domain-separated
256-bit keys of AES_GRINDING_ACCOUNTING.md. These are modeling assumptions,
not conclusions about concrete BLAKE3 or AES from collision resistance or PRP
security alone. A concrete random-tape generator adds its distinguishing error.

The mathematical hypotheses on the main codes remain the previously accepted
capacity list and affine MCA hypotheses, on each actual degree subcode:

    L_main(v) <= v n/(a-d/n),
    beta_main <= d/((a-d/n)(d/n)^2 Q).

They must hold for the selected domains and every fixed received word. Mask
lists use the proved alphabet-independent Johnson bound, not a mask capacity
assumption. Mask affine MCA uses the explicit BCHKS25 Johnson bound lane by
lane. No discrete-log, curve, lattice, or pairing assumption is introduced.

## 2. Fixing oracle words at Merkle commitment time

Knowledge soundness needs more than the statement that two inconsistent
openings imply a collision. It needs one fixed row word before each challenge.
The addressed random-oracle query table gives such an extractor.

When a root is committed, search the table for a query at its exact root
address with that output digest. Recursively follow canonical internal-node
payloads at their exact child addresses. Parse canonical leaf payloads into
the row word. For any missing node, malformed canonical payload, or unknown
subtree, assign a fixed default subword, such as all zeroes. Freeze this virtual
word at commitment time. The extractor may materialize all rows; this is
polynomial in the committed oracle size and is not a succinct-verifier claim.

Outside random-oracle collisions, two different already queried inputs cannot
explain the same digest. If a later valid path differs from the frozen word,
take the first unresolved node on its path. Its required digest was fixed at
commitment time. The prover must later obtain that digest at the node's exact
address. If that input had already been queried, it would have been included
in the extraction. For one fixed target, this fresh preimage hit has probability
at most 2^-256 per external query. One query names one address. A malicious
prover can nevertheless reuse an address across branches with different fixed
target digests, so the global experiment must count those targets explicitly.

A randomly chosen root with no earlier hash query is simply an unresolved
root node. Its later valid opening has the same preimage obligation. A query
under another proof nonce, role, depth, position, or parameter identity does
not establish a node for this tree. Noncanonical leaf values are rejected by
the real verifier; they cannot become legal code symbols through extraction.

Let R count distinct roots exposed before their next challenge across all
examined prefixes. Let Q_H count external node queries, and let H count honest
node queries. Every unresolved target is either one of those roots or a child
digest in an already recorded internal-node payload. Hence the number of
distinct target records C is at most R+2(Q_H+H). Root exposures can be charged
to the first transcript query after their commitment, or to final verification;
unqueried private branches need no extraction. With J=9 trees per proof and
H_FS exposed challenge prefixes, R<=J(H_FS+1) is conservative.

The ideal fixed-word experiment therefore differs by at most

    epsilon_commit <= epsilon_domain
                      + (Q_H+H)^2/2^257 + (Q_H+H) C/2^256.

These events are separate from the leaf-guessing events in the privacy proof.
For the specified geometry H<2^30 is a generous bound. The executable ledger's
2^-126 normalized allowance dominates this expression for query budgets up to
2^100, counting transcript and node queries together. It is a conservative
reserve, not a newly assumed binding level. Addressing removes the number of
leaves from each guess; it does not remove maliciously reused target digests.

## 3. Repairing the outer candidate accounting

The old source-level outer ledger sums 1105/Q. It counts first/second sumcheck
degrees, the permutation identity, batching, and mask coefficients. It does
not charge selection of a source/message candidate after the outer coins.
Multiplying that aggregate by the entire candidate count is a conservative
diagnostic, but a transition-level argument is sharper.

Let L_src=L_main(64) and let M be the static mask-list bound, conservatively
the complete-mask Johnson bound. The five relevant outer event families are:

| Event | Contribution before ticket treatment |
| --- | --- |
| Initial gate/permutation identity block | 27 L_src/Q |
| First mask-combining epsilon | L_src M/Q |
| Each of 26 first sumcheck coordinates | 7 L_src M/Q |
| Public group-vector batching | 2/Q |
| Second epsilon and 28 degree-15 coordinates | (1+28*15) M/Q |

For the initial block, the gate identity has total degree at most 24 and the
permutation identity degree 26. For an invalid candidate, the probability that
both relevant identity values vanish is at most26/Q. Their independent
composition scalar contributes another 1/Q. Oracle masks vanish on the Boolean
cube, so this event does not depend on their private coefficients. The public
equality/composition/permutation challenge coordinates form one block before
the first prover wire and can share one ticket.

For the first epsilon and each scalar round, fix a candidate source tuple and
static mask message. The candidate main polynomial and mask polynomials are
then fixed. The epsilon identity is affine; each round-polynomial difference
has degree at most seven. Union over L_src*M candidates at that prefix. The
logical masks can be nonlinear inputs to the gate polynomial; after fixing
the candidate those are constants, not extra challenge degrees.

The second main sumcheck polynomial depends only on the public permutation
index, public first-round point, and group-combination point. It has no source
witness selection factor. Only the committed second mask coefficients require
the factor M. The public group-vector error similarly has no source factor.
These latter events are below the target without tickets, but remain charged.

There are therefore 28 necessary outer nonce sites: the initial identity
block, first epsilon, and 26 first-round wires. The code must not apply one
early ticket to all later adaptively chosen wires. The total candidate profile
has 57 nonce sites including the 29 PCS sites.

## 4. Conditional knowledge-soundness theorem

Assume the protocol and models of Section 1, and the exact degree, layout,
query-budget, and prefix predicates stated there. For every classical prover,
the round-by-round extractor of SMALL_WRAPPER_RBR.md recovers a satisfying
base-field source witness unless a charged bad transition occurs. The source
alphabet restriction follows from base-field Vandermonde interpolation on
more than d agreeing base-field points. It is not an extra assumption.

OOD accounting correction: the inherited numerical ledger is historical and
its displayed two-point bound must use the actual exclusion union. The switch
polynomial is `M(X)+X^mu R(X)+X^(mu+s)P(X)`, with strict degree
`d_source+2=mu+s+2`. A larger inherited numerator remains conservative.
The sampler excludes the current, natural-folded and next domains, plus zero
and the preceding point. A safe denominator is
`Q-(16*n_source+n_source+16*n_destination)-2`, not one subtracting only the
next domain. Multiply the square of this degree/denominator ratio by the
candidate-pair count. [The full Johnson audit, Section 4](SMALL_WRAPPER_JOHNSON_PROOF.md#4-switches-ood-tuples-and-source-queries)
gives the exact layout and chronology. This correction is numerically tiny
at Q approximately 2^128, but the theorem refers to the corrected bound;
the historical JSON has not been rewritten.

Write delta_e for each raw event bound in `ledger.json`, with the preceding
OOD correction. For unticketed events,
let H_e count fresh challenge exposures. For ticketed events, let H_e count
challenge exposures, D_e cipher queries, D_inv,e inverse queries, and M_e the
largest number of exposed cipher pairs under one key. Include verifier
exposures. The probability of failure is at most

    epsilon_commit + epsilon_transcript + epsilon_DRBG + epsilon_key
      + sum_unticketed H_e delta_e
      + sum_ticketed delta_e * [2^(-g_e)(H_e+D_e)/(1-M_e/N)
                               + H_e D_inv,e/(N-M_e)].

Here epsilon_key is the key-assignment collision/prequery term proved in the
AES accounting note. `SMALL_WRAPPER_TRANSCRIPT_AUDIT.md` maps the inspected
full-stream transcript to canonical XOF queries. In that explicit ideal-XOF
experiment epsilon_transcript is zero. The indexed Merkle identity-key
collision/prequery loss from that audit is included in epsilon_commit.
The random-tape replacement term is zero in the uniform-randomness experiment.

The extraction proof proceeds backward from the terminal blinded polynomial.
At every scalar challenge, erase-correct the main candidate and retain the
packed mask candidate. At a code switch, project the new joint mask candidate
onto the old coordinates; common row agreement survives that projection.
The OOD tuple isolates the destination-message/source-seed pair before source
queries. At the initial four-coin batch, two affine MCA steps recover the
three source candidates. The candidate-aware outer transitions then recover
the gate and copy relations. The finite-list counts at every step are fixed
before the corresponding challenge, as required by the ticket-pair lemma.

The extractor need not enumerate or efficiently list-decode the capacity
balls. The terminal revealed polynomial gives its first candidate. Given a
child candidate, scan the fixed oracle words for its agreement set, then
interpolate the parent coordinates on that set. MCA guarantees consistency;
the agreement threshold supplies more points than the occupied degree.
At a switch the already recovered destination and seed messages determine
the predecessor polynomial. List bounds are used only in the failure analysis.
Thus no additional efficient capacity-list-decoding assumption is hidden here.

The Fiat-Shamir accounting charges the first bad-to-good transition along an
accepted transcript to an exposed challenge at its canonical prefix. A prover
may branch after earlier tickets, but a new wire has its own ticketed prefix.
No discount is assigned retroactively. This proof relies on the full fixed-word
and canonical-prefix predicates; root binding alone would not establish them.

## 5. Conditional zero-knowledge theorem

Under the same classical programmable-ROM model and uniform independent
randomness, the online simulator in SMALL_WRAPPER_OUTER_AUDIT.md followed by
SMALL_WRAPPER_COMPILER.md simulates the full public proof view. For one proof,

    Adv_ZK <= epsilon_DRBG + epsilon_domain
              + Q_leaf/Q + (Q_node+Q_pre)/2^256.

The identity-key collision/prequery term epsilon_domain is defined in
`SMALL_WRAPPER_TRANSCRIPT_AUDIT.md`. Its domain is 256 bits; it is not a
leaf-count multiplier on the 128-bit field-guess term.

For multiple proofs, add the public instance-nonce collision term and sum the
per-instance addressed-query budgets. The simulator handles Boolean witness
mask coordinates with the same public abort/retry behavior as the prover.
There is no witness-dependent abort predicate. If an implementation handles
successful proofs by conditioning rather than matching that behavior, charge
its separate conditioning loss explicitly.

The full field-view coupling is essential to this statement. The 659 outer
private values are generally conditioned by the outer transcript. The PCS
simulator treats them as arbitrary auxiliary inputs satisfying the public
relations; it does not resample them independently. The future 64 PCS mask
coefficients remain independent because no preceding field message uses them
and the static encoding is not queried until the terminal phase.

For the static container, its own encoding-seed directions never enter any
outer or sumcheck message. For dynamic containers, their own encoding seeds
also stay separate from their correlated message values. Perturbing an old
source seed while fixing its exposed rows can be canceled in the next OOD
pads, the switch container's query seeds, and the terminal fresh pad. These
are invertible translations of independent randomness. They preserve all
public field messages and leave every unqueried narrow leaf uniform in F.

Every external leaf-hash query names one exact node address. In the ideal
simulation its random-oracle record is independent of that still-hidden field
direction. The chance of a conflicting hidden input is at most 1/Q per query.
There is no factor for the number of leaves. Internal-node guesses require
an unknown 256-bit child label. Failed real guesses need not preserve the real
posterior: the proof compares ideal and real games until their first conflict.

This theorem does not follow merely from pairwise rank at two chosen challenge
tapes. It uses the online outer bijection, complete query accounting, the full
seed/terminal translation, and addressed lazy-oracle simulation together.

## 6. Concrete accounting and implementation gates

The current model instantiates all priced events at total oracle budget 2^100.
It adds them conservatively. The optimized target 102 schedule has a combined
normalized coefficient of 102.1986 bits, with 2,805,989,376 expected AES candidate
tests. Uniform difficulty 30 has 104.7807 bits and substantially more work.
These are coefficients in a query-budget bound, not failure probabilities of
2^-102 against a 2^100-query prover. No benchmark is implied.

The inherited conservative expected-size ledger below includes the initial
query increase, scalar fresh-main leaves, all updated seed reveals, 57 ticket
nonce slots, the 32-byte instance nonce, and 992 reserved bytes. The exact
codec audit supersedes that reserve: it removes the reserve and one retained
32-byte fresh-mask root. Its deterministic complete-submission bound leaves
12,312 bytes below 128 KiB.

| Byte-ledger item | Expected bytes |
| --- | ---: |
| Common-point entry and packed masks at inherited main-query counts | 112,489.95 |
| Initial q=27, terminal q=8, and scalar fresh-main leaves | 2,206.64 |
| Additional ticket nonces: (57-8)*8 | 392 |
| Final seed reveal: (10-7)*16 | 48 |
| Fresh indexed proof-instance nonce | 32 |
| Unallocated framing reserve | 992 |
| Total | 116,160.59 |

The static container occupies 724 coordinates: 723 values plus one explicit
padding coordinate. The first dynamic message contains 29 folded source-seed
coordinates and two OOD pads, for 31 fields. Four-coin batching adds transcript
outputs but no serialized field elements. Root eliminations and framing
simplifications are conservatively not credited.

Before marking the implementation conformant, verify:

- actual code degrees include all seed/OOD coordinates and enforce high zero
  padding; the unused static alignment coordinate is allowed to be arbitrary;
- powered cosets and lifted domains satisfy every main-list packing premise;
- the initial outer identity block and first epsilon each have their own ticket;
- every first outer sumcheck wire and every PCS scalar wire has its specified
  ticket, and the verifier uses the identical schedule;
- all five claim weights, source weights, and private covectors use the same
  four-coin batch object and validated claim order;
- all mask roots share one row domain and one terminal query tuple;
- logical outer/private coordinates and fresh sumcheck coordinates never alias;
- early terminal pads and future masks remain unread until their assigned use;
- both OOD points are derived before either answer, with canonical exclusions;
- source exposure budgets include reconstructed rows and all leaf expansion;
- every actual source/mask seed count matches the declared complete budget+2;
- all Merkle nodes include their canonical addresses and proof-instance nonce;
- field, proof, address, parameter, and nonce encodings reject ambiguity;
- fresh random tapes are independent across proof instances and roles.

The existing Goldilocks `Random` implementation uses rejection sampling, and
the quadratic sampler calls it independently for each component. That inspected
implementation matches the uniform-field premise. The inspected call sites,
geometry checks, and composed proof tests are mapped to these requirements in
[SMALL_WRAPPER_CONFORMANCE.md](SMALL_WRAPPER_CONFORMANCE.md). The accepted
full-size application proof remains unexecuted. The profile remains explicitly
uncertified; neither those tests nor a successful full-size run would establish
the stated mathematical and ideal-primitive assumptions.
