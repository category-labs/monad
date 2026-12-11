# Privacy of the common-point wrapper repair

The private common-point entry has a constructive privacy argument at the
level of field messages. The old continuation has two additional privacy
problems that the entry-only rank check did not model:

1. Four-value terminal fresh leaves expose extra folded-source evaluations.
2. Query-count-sized RS randomness does not hide an unsalted Merkle root after
   all its query values are known.

Both have small candidate repairs. Use one-value terminal fresh leaves, retain
two extra RS seed coefficients per active lane, and bind every Merkle node's
address into its hash input. `SMALL_WRAPPER_COMPILER.md` specifies the compiler
and records its experimental implementation. Small complete outer proofs
exercise that implementation; the full pinned fixture remains a separate
conformance check. Soundness is separate and is not established by the privacy
argument below.

## 1. Observer and commitment boundary

Fix the public outer transcript and five common-point claims. The relation is

    mu = F_b(r) + <lambda,a>.

Here F_b is the public linear combination of committed source polynomials,
a is the private outer mask pool, and lambda is a public covector. Consider
two choices of source data and a satisfying the same public relation. The PCS
continuation must not distinguish those choices. Its sumcheck masks and RS
encoding seeds must be fresh relative to the supplied data.

First consider an ideal commitment interface that publishes opaque handles
and exposes only requested codeword values. A handle also binds one immutable
codeword. The algebraic argument concerns this interface. Real Merkle roots
are additional messages and require the compiler analysis in Section 5.

All query counts below refer to the union of distinct rows actually revealed
for a lane across the complete interaction. Include rows reconstructed from
other public messages. Counting only explicit query indices is insufficient.
Repeated queries consume no additional interpolation dimension.

## 2. Two additional problems in the old continuation

### 2.1 Terminal fresh leaves expand the query budget

The base case publishes the coefficients of Z=B+gamma V, where V is the folded
source polynomial including its encoding seeds and B is the fresh pad. It
opens B at the final query rows. With `fresh_main_leaf_group_size=4`, an
authentication path includes four consecutive B values even if only one row
was requested. The compact codec removes the requested B value when it can
be reconstructed; it retains the other values in that leaf.

For every such extra row x, an observer with gamma != 0 computes

    V(x) = (Z(x)-B(x))/gamma.

The original source need not be opened at x for this computation. Thus q
requested fresh rows can disclose up to 4q distinct folded-source evaluations.
The old parameter derivation gives that source only q seed coefficients.

In a scalar lane V(X)=M(X)+X^m R(X), with deg(R)<q, q distinct nonzero values
are independent of M. At more than q rows, the seed-image rank remains q and
the additional values expose linear constraints on M. This is an algebraic
disclosure; a hash assumption cannot repair it. A formal ZK counterexample
for the entire execution relation would additionally identify two satisfying
execution witnesses distinguished by those constraints.

Source locations: `pcs/whir/zk.rs::oracle_shape`, configuration default
`fresh_main_leaf_group_size=4`, and
`pcs/whir/zk/base_case.rs::{write_hiding_extension_base_case,reconstruct_fresh_main}`.
The relevant operations are its `fresh_main_tree` opening and public
`blinded_message`/`blinded_randomness` coefficients.

**Repair:** use one-value terminal fresh leaves. Alternatively budget all
exposed fresh-leaf positions in the source randomness, but that costs more
revealed coefficients and preserves unnecessary data disclosure.

### 2.2 Exact query privacy does not hide the root

The old main encoding uses `randomness_rows=aggregate_query_budget`. Suppose
the q requested rows are distinct. Given a candidate message M and the q
public lane values, the verifier can interpolate the q coefficients of R.
The encoding is now determined for that candidate. The leaf compressor hashes
canonical field bytes without additional private salt; the resulting Merkle
root is a deterministic candidate-consistency check.

This is an analytic failure of the claimed commitment-hiding interface. It
does not require extracting the actual message, a discrete logarithm, or a
hash collision. We have not implemented a candidate decoder or tested an
emitted wrapper proof. Distinguishing two valid witnesses for the full outer
relation remains a separate relation-specific obligation.

Source locations: `pcs/whir/zk.rs::{oracle_shape,write_hiding_commitment}` and
`merkle/goldilocks.rs` leaf compression. Encoding randomness is passed to the
RS encoder; only the resulting field values enter the Merkle tree.

**Repair:** give each active lane extra independent seed coefficients. A
single extra coefficient makes every unqueried row marginally uniform after
q queried rows; two make every two unqueried rows jointly uniform. Keep two
for the candidate implementation. Root compilation still needs node-address
separation or a separate analysis of repeated hidden hash inputs.

## 3. Constructive privacy of the field-message continuation

The following components yield a simulator for the ideal commitment interface.
They also explain why adding seed slack is compatible with the existing
terminal reveal. This argument assumes complete query accounting, independent
randomness roles, exact verification of the joint relation, and no premature
use of terminal pads. It is not a Fiat-Shamir theorem.

### 3.1 Masked sumcheck surjectivity

Consider k rounds of the odd-characteristic kernel. The main round degree is
at most D, and each independent mask z_j has degree at most D. In the actual
four-round fold D=3, while the main degree is two. The public input is the
joint claim J=P+S. Define E_j=z_j(0)+z_j(1). The initial mask target is

    A_z = 2^(k-1) sum_j E_j.

Because the characteristic is odd, A_z is uniform. Condition on A_z and on
any endpoint tuple (E_0,...,E_{k-1}) with the required sum. A mask conditioned
on E_j still has D independent coefficients. Indeed, fixing the coefficients
of degrees 0,2,...,D uniquely determines the linear coefficient.

At round j, the transmitted polynomial is a nonzero scalar multiple of z_j
plus the main round polynomial and a constant depending on the carry, previous
mask evaluations, and future endpoint sums. The compressed wire contains
exactly the coefficients of degrees 0,2,...,D. Its dependence on the D free
mask coordinates is an invertible scalar map. Its endpoint sum is the current
public sumcheck claim.

Consequently, the D transmitted coefficients are uniform among the round
polynomials consistent with that public claim. Their distribution is independent
of the private main polynomial and carry S. This holds for every epsilon,
including zero, and every preceding challenge sequence. After the next
challenge, the next public claim is computed from the public polynomial.
Induction gives an online field-message simulator. It samples A_z, samples
each consistent round polynomial, and updates the public claim.

There are k(D+1) mask coordinates and 1+kD transmitted fields. The remaining
k-1 endpoint degrees of freedom explain the three-dimensional kernel in the
four-round probe. The argument is for the unchanged odd-characteristic kernel;
the binary-field policy has a different construction.

### 3.2 Source and mask-code queries

For a lane with message M of degree below m, write its encoding as

    E(X)=M(X)+X^m R(X).

Let R have q+e independently uniform coefficients, where q bounds the lane's
complete distinct-row exposure and e is positive. At q distinct nonzero rows,
the first q seed coefficients form an invertible scaled Vandermonde matrix.
Hence the query values are uniform, independently of M, even when the next
row is chosen from the preceding query answers.

For a fixed query set S, the differences between seed polynomials preserving
all its answers have the form

    delta R(X) = Q_S(X) U(X),    Q_S(X)=product_{x in S}(X-x),
    deg(U) < q+e-|S|.

At an unqueried nonzero x, the multiplier x^m Q_S(x) is nonzero. With e>=1,
E(x) remains uniform. With e>=2, any two distinct unqueried rows have joint
full rank. Lanes need independent coefficients; zero-filled padding lanes do
not contribute entropy.

The initial source may use base-field coefficients: its messages, seeds,
and query points are all in the base field. Its public extension-field fold
is a deterministic linear transformation. Later source and mask encodings
use full extension-field seeds. For the target flow, the terminal source is
an extension-field destination after code switching; it is not a lone folded
base-field lane whose extension-field rank would need a separate argument.

### 3.3 OOD answers and code switches

A code-switch auxiliary group stores the folded old source seeds followed by
t independent OOD pad coefficients. It is auxiliary data, not the mask for
the following sumcheck. Each OOD answer has the form

    answer(x)=M(x)+X^m R_old(x)+X^(m+r) P_ood(x) evaluated at x,

where r is the old seed count and deg(P_ood)<t. At t distinct nonzero OOD
points the pad contribution has full Vandermonde rank. Thus these answers
can be sampled independently of M and the old seeds. This remains true for
sequentially chosen distinct points. The backend explicitly excludes zero
and repeated OOD points. Sampling the complete OOD tuple before answering is
a separate proposed soundness repair and is compatible with this argument.

The destination gets fresh RS seeds. The batched previous claim, OOD answers,
and source query values produce another public joint claim. The next sumcheck
uses independent masks and therefore satisfies Section 3.1. Induction applies
at every switch. Merely copying old source seeds into auxiliary data is safe
at this boundary; using them as fresh sumcheck coefficients would not be.

### 3.4 One joint terminal blind

Let v contain all terminal main, auxiliary-mask, and seed coordinates. Let l
be the public covector with zero entries on coordinates absent from the joint
claim, so <l,v>=C. The pad b is independent and uniform over the complete
coordinate space. The prover sends d=<l,b>, receives gamma, and reveals
z=b+gamma v. Therefore

    <l,z>=d+gamma C.

Given C, sample d from the image of the linear map l, then sample z uniformly
from that affine constraint. This is the exact distribution; if l=0 then
d=0 and the constraint is vacuous. The distribution does not depend on v.

For a difference delta v preserving the joint claim, translate
b to b-gamma*delta v. The public reveal and d remain unchanged. In particular,
revealing the blinded encoding seeds does not determine the original seeds.

At each queried code row, linearity gives

    E_b(x)=E_z(x)-gamma E_v(x).

Thus a fresh query at the same row discloses no additional field information
once the original query and z are known. One-value fresh leaves enforce this
same-row condition for the terminal main code. Paired mask leaves already
open matching original/fresh rows. Precommitted pads must remain unused before
the terminal step; in the ideal commitment model their early handles expose
no information and do not change this distribution.

These facts give a field-message simulator by composition. They also give an
affine coupling for each complete public challenge/query transcript: interpolate
encoding shifts, use the sumcheck bijections, interpolate OOD pads, and translate
the terminal blind. A full implementation regression should instantiate this
coupling across the actual outer protocol and every continuation boundary.

## 4. Algebra-only regression

Run `python zkvm/wrapper/tools/privacy_repair_rank.py`. It writes
`results/old-masking-repair/privacy-rank.json`.

The test uses a scalar lane over Goldilocks, 16 message coefficients, and three
seed coefficients. Three disjoint four-value fresh leaves expose 12 rows.
The random-image rank is three while the full message-plus-randomness image
has rank 12: nine linear dimensions are unmasked. With one-value fresh leaves,
all three exposed dimensions are masked. Adding one or two seed coefficients
gives conditional rank one or two at the corresponding new unqueried rows.

This is exact algebra for the query geometry. It does not decode commitments,
extract a witness, or implement an emitted-proof distinguisher.

## 5. Candidate v2 Merkle compiler

### 5.1 Address every hash input

Bare-value hashing identifies equal values at different locations. Correlations
among hidden values can therefore become correlations among public digest
messages. Marginal entropy of each value does not by itself justify replacing
the whole tree by independent random node labels.

Define an injective, canonical node address with these fields:

    protocol/version, parameter identity, proof-instance identity,
    tree role, chronological tree number, hash kind, depth, position.

Tree roles distinguish initial grouped sources, destination sources, static
auxiliary/mask pools, dynamic switch pools, and terminal fresh main data.
Paired original/fresh data is one leaf payload in a single role. Independently
committed roots must never share an address. The proof-instance identity must
be unique across honest invocations: use a caller-guaranteed unique identifier,
or a fresh public 256-bit nonce absorbed before every commitment. If a nonce
is needed, it adds 32 bytes once per proof, not per leaf.

Hash a leaf as H(address || length-framed canonical payload). Hash an internal
node as H(address || ordered child digests). Leaf and internal tags must differ.
Include depth and position for internal nodes. Fixed fields may be supplied
through a separately specified keyed/domain-separated hash interface, but
the mapping must remain injective. Repeated verifier requests for one node
use the same address and payload. A root address can also be its top internal
address; no circular dependence on the root value is allowed.

All addresses are derivable from the public proof structure. They add no
per-opening communication. This changes the commitment algorithm, so it needs
a distinct registration and independently tested prover/verifier encoding.
Existing optimized bare-value leaf kernels are not automatically compatible.

### 5.2 Residual entropy, including paired roots

Condition on the ideal field-message view. For a code with e>=1 spare seed
coefficients and W independent active extension-field lanes, an unqueried
leaf has W*log2(|F|) bits of min-entropy. Initial base-field leaves instead have
W*log2(|B|) bits. This statement requires the full-query budget and the coupling
of Section 3; it is false for the original exact-budget encodings.

In a paired terminal leaf, public z fixes the fresh projection as
E_b(x)=E_z(x)-gamma E_v(x). The joint leaf has the entropy of E_v(x), not twice
that entropy. For gamma=0 the fresh projection is public, but the original
projection retains its entropy. In a separately committed fresh-only tree,
gamma=0 makes the entire pad public; the simulator must compute that tree
honestly instead of treating its nodes as hidden. The zero event has probability
1/|F| for an unbiased challenge, but handling it explicitly avoids relying on
an abort. Public constant or padded leaves must similarly be computed honestly.

For gamma!=0, a fresh-only unqueried leaf has the same entropy as its original
projection. A width-one extension leaf therefore has approximately 128 bits
of entropy, even with two spare seed coefficients. Extra coefficients increase
joint rank across rows; they do not increase the entropy of one field value.

### 5.3 Explicit random-oracle obligation

With distinct node addresses, the simulator can use a lazy Merkle tree: assign
random digests, expose requested field values through the ideal interface,
and program the addressed leaf/internal queries needed for authentication.
The failure event is that the adversary has already queried an honest hidden
node input that the simulator needs to program, or that digest collisions
cause inconsistent programming.

If hidden leaf u has conditional min-entropy h_u and the adversary makes Q_H
hash queries, a conservative no-hit contribution is

    Q_H * sum_u 2^(-h_u).

Address separation permits a tighter budget allocation across addressed
queries, but the displayed union bound is sufficient as a first screen.
Internal-node guesses and digest collisions have separate 256-bit terms;
do not describe a 256-bit digest as providing 256-bit collision security.
Classical generic digest collision work is approximately 2^128.

For roughly 2^20 width-one extension leaves, the displayed leaf term is about
Q_H/2^108. Wide source/static leaves contribute much less. This is a work-budget
coefficient, not an unconditional 108-bit statistical error. For example,
Q_H=2^100 gives a bound near 2^-8 from that coarse screen. The final ledger
must use actual node counts, all proof invocations, internal-node terms, and
the same security convention as the soundness ledger.

To promote this compiler sketch to a theorem, formalize the lazy-tree machine,
its shared random-oracle domains with the transcript, and its conditioning on
previous no-hit events. Establish the entropy claim against that machine,
not just for a fixed field transcript. The fixed-transcript affine coupling
and node-address specification provide the required ingredients but are not
a completed adaptive Fiat-Shamir proof. Fiat-Shamir simulation and grinding
also need their explicit programmable-oracle model and query bounds.

## 6. Recommendation

Continue with the private common-point entry. Set terminal fresh leaf width
to one, retain `total_revealed_rows+2` seed coefficients per active lane, and
make addressed hashing part of the next compiler registration. Preserve the
same-row paired openings and joint terminal claim. These repairs retain the
8-byte initial source representation and require no curve assumption.

The immediate validation target is the complete field-view coupling on a small
real outer-plus-PCS proof, followed by an addressed-hash compiler proof and
measurement. Salted leaves are a fallback if the compiler proof cannot be
closed; they should be costed explicitly rather than treating current roots
as automatically hiding. None of the privacy arguments removes the separate
mask-list or grinding obligations in soundness.
