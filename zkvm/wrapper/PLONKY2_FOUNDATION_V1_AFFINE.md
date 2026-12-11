# F2: finite affine batching and folding

This note proves the batching and folding obligation for
[Foundation v1](PLONKY2_FOUNDATION_V1.md). The result is a public-coin statement
about fixed received words and fresh independent field challenges. It does
not assert knowledge soundness or zero knowledge of the complete packet.
Commitment extraction and Fiat–Shamir compilation remain obligation F5.

The dependency is Chiesa, Weissenberg, Yogev and Zheng, *Affine Combiners for
Reed–Solomon Proximity Gaps*, arXiv:2611.15128v2, specifically Theorem 4.10 and
the proofs of Theorems 5.1 and 5.2. The paper is available under CC BY 4.0.
The reduction below restates the required finite interface and derives its
application to our protocol; it does not claim a new proximity theorem.
[Published version](https://arxiv.org/html/2611.15128v2).
The retained HTML has SHA-256
`9913cb21b82930c2572dc8337017f176c3ab3add0b38ebba885661213d4c48a2`.

## 1. Objects and finite admissibility

Let K be a finite field of order Q and let D be a set of v distinct elements
of K. Received words are arbitrary functions D->K. They need not be low
degree or honestly generated. In the wrapper, K is the quadratic extension
of Goldilocks, and every evaluation domain lies in its Goldilocks subfield.

Use d for an **inclusive** output degree bound. The implementation's d_i
are **strict** bounds, so its output degree parameter is d_i-1. Fix integers
d,A with 1<=d<v, 1<=A<v, and A^2>v*d. Choose positive integer interpolation
parameters mu,C. Define

\[
 M=\min\!\left(C,\left\lfloor\frac{\mu A-C-1}{d}\right\rfloor\right),
 \qquad B=\left\lceil\frac{A+\sqrt{vd}}2\right\rceil-1.
\]

Require M>=1, B^2>v(d+1), and the strict interpolation inequality

\[
 \sum_{j=0}^{M}(C-j+1)(\mu A-C-dj)
 >v\sum_{j=0}^{\min(M,\mu-1)}(C-j+1)(\mu-j).                 \tag{1}
\]

For the equal-degree application also require (A-1)^2>vd and A-1>d.
All these tests concern integers, apart from the exactly specified rounded
square root. No asymptotic constant is used. Set

\[
 L(v,a,e)=\left\lfloor\frac{v(a-e)}{a^2-ve}\right\rfloor,
 \quad
 T(v,d,A;\mu,C)=
 \frac{L(v,B,d+1)\max\{Q,\binom v2\}+C^2
       +4d^2M^2C^3\bigl(v/(A-B)\bigr)^2}{Q^2},             \tag{2}
\]
and
\[
 E(v,d,A;\mu,C)=T(v,d,A;\mu,C)+\frac{L(v,A-1,d)}Q.        \tag{3}
\]

The use of L always includes its positive-denominator condition. Above,
B<A follows from A>sqrt(vd). Formula (2) retains the general maximum; replacing
it by Q additionally requires Q>=binom(v,2). That inequality holds for our
quadratic field and v<=2^32, but is not needed by this statement.

In the paper's notation, its field order q is our Q, its block length n is
our v, its interpolation multiplicity m is mu, and its interpolation degree
D is C. Taking eta=A/v-sqrt(d/v) gives 0<eta<1-sqrt(d/v). Theorem 4.10
permits direct choices of mu,C satisfying (1). We do not import the stronger
length hypothesis needed only for the paper's simplified asymptotic bound.

## 2. The simultaneous one-level guarantee

Fix any number k>=1 of pairs of words (f_j,g_j), all on D. Sample a common
pair (u,nu) uniformly from K^2 and define

\[
 w_j(x)=f_j(x)+(u+\nu x)g_j(x).
\]

Except with probability at most T, the following holds simultaneously for
every tuple of polynomials P_j of degree at most d. If their joint agreement
set with the w_j has size at least A, there are polynomials F_j,G_j with
degrees at most d and d-1 such that

\[
 P_j=F_j+(u+\nu X)G_j,
\]

and the tuple (F_j,G_j)_j disagrees with (f_j,g_j)_j at at most one position
of that joint agreement set. The single discarded position is common to
all pairs. There is no multiplier k in T.

**Import justification.** For one pair this is Theorem 4.10. For several
pairs, use a K-basis of a degree-k extension L/K to pack the tuples. Packing
commutes with evaluation and multiplication by u+nu*x because x,u,nu lie
in K. Equality of packed symbols is equivalent to coordinatewise equality.
The proof of Theorem 5.2 explicitly handles this coefficient extension with
challenges still in K. Before its asymptotic simplification it bounds the
exceptional pairs by the numerator of (2). Its interpolation and geometric
degree counts retain mu,C,M; the persistent-list count retains the same
agreement bound. A nonzero affine equation over L has at most Q solutions
in K^2, and the nonpersistent count covers the subset with challenges in
K^2. Division is therefore by Q^2, **not** by |L|^2. Unpacking gives the
stated common loss. This use of the finite count is in the published proof
of Theorem 5.2, rather than a substitution of a new field size into its
displayed simplified theorem. [Sections 4–5](https://arxiv.org/html/2611.15128v2#S5).

Now sample a common independent triple (theta,u,nu) in K^3 and instead set

\[
 w_j(x)=g_j(x)+(u+\nu x)(f_j(x)+\theta g_j(x)).             \tag{4}
\]

The corresponding guarantee has error at most E. Both recovered input
degrees are at most d-1, the polynomial identity is (4), and at most one
common agreement position is lost.

**Derivation of the extra term.** Before any challenge, form the list of
polynomial tuples (F_j,G_j)_j of degrees at most d that jointly match the
input words on at least A-1 positions. Distinct tuples coincide on at most
d positions. If there are l tuples, trim each support to A-1 and count
point multiplicities. Cauchy–Schwarz gives

\[
 l^2(A-1)^2/v\le l(A-1)+l(l-1)d,
\]

so l<=L(v,A-1,d). For fixed theta, the asymmetric guarantee applied to
(g_j,f_j+theta*g_j) recovers U_j,V_j with deg U_j<=d and deg V_j<=d-1.
Put G_j=U_j and F_j=V_j-theta*U_j. These belong to that prechallenge list.
If any G_j has a nonzero degree-d coefficient, the equation

\[
 [X^d]F_j+\theta[X^d]G_j=0
\]

determines at most one theta for this tuple. Union over the list contributes
L(v,A-1,d)/Q. Outside that event, all G_j and hence all F_j have degree
at most d-1. The asymmetric failure probability is at most T for every
fixed theta. Averaging and adding the list term proves (3). This is the
equal-degree argument of Theorem 5.1 applied to the simultaneous guarantee.

### Designated sets and later choices

The guarantee controls every polynomial tuple on its **entire** agreement
set. Consequently, it controls any subset S of that set with |S|>=A: the
same witnesses lose at most one point of S. S and the polynomials may be
selected after seeing all challenges, including later protocol messages.
There is no union bound over S, polynomials, or later continuations. This
follows from the universal conclusion outside one exceptional event, not
from an independence assertion about the selected S.

## 3. Sequential composition with shared challenges

Start with 2^r words. At level j=1,...,r use (4) on adjacent pairs, with
one fresh triple shared across that level. A fixed base bound e means that
initial polynomial representatives may have degree at most e. The inclusive
output bound at level j is e+j. Let A be common to all levels, and choose
admissible interpolation parameters for every (v,e+j,A).

There is an event of probability at most

\[
 \sum_{j=1}^r E(v,e+j,A;\mu_j,C_j)                       \tag{5}
\]

outside which every final polynomial P of degree at most e+r and every
designated agreement set S of size at least A+r has simultaneous input
representatives of degree at most e. Their composed identities equal P,
and they agree with all input words on S except at most r positions.

**Proof.** Reveal triples in forward order. The words at level j are
deterministic functions of earlier triples and the fixed input words. For
every such history, the next triple is fresh and the one-level bad event
has conditional probability at most its term in (5). Taking expectations
and then a union bound establishes the total failure bound. No conditioning
on the success of later levels is used.

Outside all those events, work backward from P and S. At each step the
simultaneous guarantee recovers the whole parent tuple and discards at most
one common point. Before every application the surviving set has at least
A positions. Repeating r times gives the stated degrees, identities, and
loss. The universally quantified one-level event permits the parent tuples
to have been selected by the later steps of this backward argument.

Sampling all triples in one vector at a fixed prefix has exactly the same
product distribution as this conceptual sequential revelation. No prover
message is needed between triples. The argument does not allow input words
at a level to depend on that level's unrevealed triple.

## 4. The initial batch, including its mask

Freeze the registered raw words, their opening claims, the DEEP point, and
the mask word before the batch challenge group. Let B_0=d_0-10 and
e_B=B_0-1. The initial list consists of 2c+402 raw and divided-difference
words and enough zero words to reach 512. These are arbitrary received
words. In particular, no honest distribution is assumed for the mask.

The nine equal-degree levels have inclusive output degrees

\[
 e_B+j=d_0-11+j,\qquad 1\le j\le9.
\]

Their final inclusive bound is d_0-2. The asymmetric mask step has inclusive
output degree d_0-1 and input bounds d_0-1 for R and d_0-2 for the batch.
Choose an integer A_B with A_B>B_0 and A_B+10<=v_0. Require admissibility
at A_B for all ten applications. Define

\[
 \epsilon_B=
   \sum_{j=1}^{9} E(v_0,d_0-11+j,A_B;\mu_j,C_j)
   +T(v_0,d_0-1,A_B;\mu_*,C_*).                         \tag{6}
\]

Except with probability at most epsilon_B, every polynomial P of degree
below d_0 agreeing with U=R+(u+nu*X)*batch on a designated set S of size
at least A_B+10 has representatives for all 512 nonmask inputs of degree
below B_0, and a representative for R of degree below d_0. They agree with
their respective words on a common subset S' of S with |S\S'|<=10.
Their combination identities produce P exactly.

**Proof.** Include the nine simultaneous bad events from Section 3. After
fixing their triples, both inputs to the mask level are fixed, and its
fresh pair has failure probability bounded by the last term of (6). Reverse
the mask level first; it loses at most one point and yields the degree-bounded
batch representative. At least A_B+9 designated points remain. Section 3
then reverses the nine equal-degree levels, losing at most nine more points.
The mask representative continues to agree on the surviving subset. This
also handles a malicious mask correlated arbitrarily with the raw words.

Since |S'|>=A_B>B_0, Foundation lemma F1 now applies: decoded raw columns
are base-field polynomials, fixed columns are the registered polynomials,
and the recovered polynomials satisfy every DEEP opening claim. This last
conclusion is deterministic; the probability cost is precisely (6).
It does not yet establish the PLONK row and copy constraints, which are F3.

The recovered nonmask bound B_0 can exceed n because of the integral fold
schedule. We do not silently replace it by n. F3 must retain this slack.

## 5. One FRI fold

Let D_i be a multiplicative coset in F and r_i=2^{b_i} its fold arity.
Let D_{i+1}={x^{r_i}:x in D_i}. The domain convention ensures each fiber
has r_i distinct points and |D_{i+1}|=|D_i|/r_i. Goldilocks has odd
characteristic, and each chosen r_i divides the relevant subgroup order.

Fix an arbitrary received word G_i:D_i->K before the fold challenges.
For y in D_{i+1}, let I_y(X) be its unique interpolating polynomial of
degree below r_i on the fiber above y, and write

\[
 I_y(X)=\sum_{j=0}^{r_i-1}c_j(y)X^j.
\]

These c_j are arbitrary words on the child domain. No low-degree premise
is made about them. Set h_i=d_i/r_i, an integer, and e_i=h_i-1. The
b_i equal-degree levels have inclusive degrees h_i+j-1, for
j=1,...,b_i. The final strict bound is h_i+b_i=d_{i+1}.
Choose A_i and admissible interpolation parameters for those levels. Put

\[
 \epsilon_i=\sum_{j=1}^{b_i}
 E(v_{i+1},h_i+j-1,A_i;\mu_{i,j},C_{i,j}).                \tag{7}
\]

Except with probability at most epsilon_i, every child polynomial P of
degree below d_{i+1} agreeing with the prescribed fold on a designated
S contained in D_{i+1}, with |S|>=A_i+b_i, has coefficient representatives
C_j of degree below h_i agreeing with all c_j on S minus at most b_i points.
Define

\[
 \widehat G(X)=\sum_{j=0}^{r_i-1}X^jC_j(X^{r_i}).         \tag{8}
\]

Its degree is at most (r_i-1)+r_i(h_i-1)=d_i-1. For every retained y,
equation (8) equals I_y on the whole fiber. Thus it agrees with the committed
parent word at all r_i positions in that fiber. This follows from Section 3
and uniqueness of fiber interpolation. There is no factor r_i in (7).

### Weighted interface for F4

Permit weights omega_y on child positions, each between zero and 1/v_{i+1}.
They may depend on the full transcript. Let S be the positive-weight
positions where a chosen child polynomial agrees with the computed fold.
If its weight is at least tau+b_i/v_{i+1}, then

\[
 |S|\ge\lceil\tau v_{i+1}\rceil+b_i.
\]

It suffices to choose A_i<=ceil(tau*v_{i+1}). Deleting at most b_i points
loses weight at most b_i/v_{i+1}. The surviving fibers therefore carry
weight at least tau and agree with the parent polynomial (8). Arbitrary
weights on successful original paths induce weights with exactly this cap;
one never assumes that a partially successful fiber is uniform.

This is a deterministic weighted transfer on the common good event. F4
still must define the path weights for the actual verifier and connect final
weight to query acceptance. For batching, weights at most 1/v_0 give the
analogous ten-position loss and the sufficient threshold (A_B+10)/v_0.

## 6. Conditioning and the boundary to the ROM

In the public-coin experiment, an adversary may choose the initial received
words from any prior history, and may choose each later committed word after
seeing all preceding challenges. Freeze the current words before sampling
the next group. Equations (6) and (7) hold conditional on every such history.
Summing their bounds gives at most epsilon_B+sum_i epsilon_i for any failure
of these transfer guarantees along one experiment. Independence between
bad events is not required. Candidate polynomials, supports, and weights may
depend on all later choices because the good events quantify over them.

Do not condition challenges on the eventual success of the prover, query
acceptance, or the absence of future bad events. Such conditioning would
not justify the per-group probability bounds above.

The actual native transcript supplies these challenges using an external
hash. F5 must establish frozen words and the distribution/accounting of
each activated group, including speculative oracle queries. F2 alone does
not grant those properties to Fiat–Shamir. Bounded rejection can reject the
attempt; translating the ideal field draws into that procedure also belongs
to F5. Neither grinding nor successful query checks reduce (6) or (7) here.

There is no linear-claim protocol from the paper in this construction.
DEEP claims are represented as explicit divided-difference words, and F1
transfers them by a polynomial identity. Thus the paper's additional
interaction and error term for auxiliary linear claims are not imported.

## 7. Source correspondence checked for F2

The following observations identify the algebra being analyzed. They do not
replace the broader implementation correspondence obligation F8.

| Mathematical object | Pinned source |
| --- | --- |
| Adjacent pairing, triple order, shared triple per level | `terminal_zk/affine.rs`: `combine_value`, `reduce_values`, `reduce_polynomials` |
| Raw words, all DEEP differences, final two shifted claims, zero padding | `affine.rs`: `batch_polynomial`, `batch_value` |
| Coefficient-one mask step | The final addition in those batch functions |
| Integral strict degree schedule | `affine.rs`: `degree_schedule` |
| Residue coefficients in (8) | `affine.rs`: `fold_polynomial` |
| Fiber interpolation, including bit-reversed storage, child coordinate y | `affine.rs`: `fold_value` |
| Fresh coordinate roles without intervening prover messages | `terminal_zk/mod.rs`: `batch_challenges`, `fold_challenges` |

The batch samples extension coordinates 0 through 28 at one prefix: 27 for
nine triples and two for the mask. The fold uses 32*round+3*j+k, where
0<=j<b_i<=6 and 0<=k<3. Those indices are distinct within a group. The
values are appended after the full group is sampled. This matches the
algebraic product-distribution interface; the oracle-law proof remains F5.

## 8. Certificate, status, and remaining gaps

The accompanying [exact checker](tools/check_foundation_affine_f2.py) consumes
one already saved profile. It performs no parameter search or optimization.
It checks (1), both Johnson denominators, every inclusive degree conversion,
the batching capacity, and the integer agreement thresholds for all ten
batch applications and seven fold applications. Its output records exact
rational errors separately for the mask and equal-degree levels.
[Certificate](results/plonky2-foundation-v1-affine-certificate.json).

The fixed certificate is a nonvacuity and arithmetic check. It is not a
chosen application registration, a proof-size result, or a whole-system
security level. Every future profile must satisfy the same finite hypotheses.

F2 is closed as the public-coin reduction above, using the published finite
theorem and its simultaneous proof. No new capacity, packing, independence,
or recursion assumption is introduced. No mathematical gap was found in this
reduction. Its explicit boundaries remain:

- F3 must prove the algebraic circuit constraints from the recovered lists,
  retaining the actual decoded degrees and prefix conditioning.
- F4 must connect the transferred weights to the actual final query test.
- F5 must compile fixed words and fresh challenges into the native ROM
  transcript with adaptive budgets; no ROM security is claimed by F2 alone.
- F6 must complete the joint transcript ZK review. The soundness mask argument
  above places no honest-distribution premise on an adversarial mask.
- F7–F9 must assemble the theorem, implementation, and actual ZisK instance.

We have not independently reproved the paper's algebraic-geometry results.
They are published theorem dependencies, as intended by the foundation plan.
No protocol, parameter, prover, or verifier implementation was changed.
