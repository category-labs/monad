# F3: circuit constraints from compatible polynomial lists

This note closes the **public-coin algebraic implication** in
[Foundation v1](PLONKY2_FOUNDATION_V1.md). Given the compatible raw
polynomials supplied by F1–F2, it derives a satisfying assignment to the
registered gate and copy constraints, including the public-input digest.
Exact public-input binding additionally uses the explicit hash reduction in
Section 7. This is not a proof of the complete argument of knowledge or of
zero knowledge. No protocol, parameter, or implementation changes are made.

## 1. Inputs and registration conditions

Let F be Goldilocks, q=|F|, K/F its quadratic extension, and Q=q². Let
H=<g> have size n, and let D be the registered disjoint coset of size N.
Retain the F2 strict raw degree bound B=d_0-10 and write

\[
 e=B-1=d_0-11\ge n-1.
\]

Every recovered raw polynomial has degree at most e, **not necessarily
n-1**. Let A be the common agreement threshold A_B of F2. Require
A>B, A<=N, and A²>Ne. These are properties of the registered parameters.
The independent masking polynomial R does not enter the circuit identities.

A well-formed registration fixes the following objects before the statement
and all proof messages. These conditions define the circuit relation used
here; accepting metadata is not a proof that they hold.

* Fixed constant, selector, and sigma polynomials lie in F[X] with degree
  below n. They encode the actual registered row constants, gate choices,
  and copy classes on H.
* The 37n cell labels k_j g^r are distinct. The sigma columns encode a
  permutation of these labels whose cycles are the registered copy classes.
  Copy edges and the public-target projection use routed cells or explicitly
  fixed constants; no required copy edge is omitted from these classes.
* At each row, exactly one gate is selected. Selector groups, their indices,
  and the unused-selector value are consistent and distinct in F. If a
  gate has total degree delta in wire and local-constant indeterminates and
  its selector filter has degree s, then delta+s<=9. All gate evaluations
  implement these same polynomials. The vector has G constraint slots,
  with enough slots for every gate; set J=G+12.
* The ordered public-target projection is fixed. The circuit computes the
  same fixed-arity public-input hash as the native verifier and connects
  its four outputs to the public-input gate. This semantic correspondence
  is needed for the exact-input conclusion in Section 7.

The last two conditions must be checked for the actual registered gate set
and compiler. `validate_common` checks part of this interface, including
declared gate degrees, but cannot establish the truth of arbitrary gate
implementations or public-target semantics. F8–F9 retain those obligations.

## 2. Lists fixed at the correct prefixes

The public-coin experiment exposes complete received words at commitment
time. F5 must later supply that interface from commitments and Fiat–Shamir.
The external statement x, its arity, and its hash are already fixed. Form
three lists, containing all tuples of F-polynomials of degree at most e
that agree jointly with the indicated received words on at least A points
of D:

| List | Columns | Prefix at which the list is fixed | Next fresh coins |
| --- | --- | --- | --- |
| L_W | 135 wires | Wire words received | beta,gamma independently uniform in K |
| L_WA | Wires and 10 accumulator coordinates | Accumulator words received | alpha_0,alpha_1 independently uniform in F |
| L_WAT | Wires, accumulators, and 18 quotient chunks | Quotient words received | zeta uniform in K minus (H union D) |

Later lists may depend on earlier coins. None is filtered using later coins,
claimed openings, eventual acceptance, or F2 success. Fixed polynomials are
already known and need not be included. Projection of a tuple in a later
list is in the earlier list: its common support does not shrink on projection.
By F1–F2, the recovered raw tuple projects into all three lists.

Every list, regardless of width, has size at most

\[
 \Lambda=\left\lfloor\frac{N(A-e)}{A^2-Ne}\right\rfloor.       \tag{1}
\]

Indeed, two distinct polynomial tuples coincide at at most e positions:
choose a nonzero difference coordinate. Trim each of l agreement sets to
A positions. Their intersections have size at most e. If m_z is the
number of these sets containing z, Cauchy–Schwarz gives
l²A²/N <= sum_z m_z² <= lA+l(l-1)e. Rearrangement gives (1).

These are algorithmic lists once the received words are available. Each
column can be list decoded at agreement A>sqrt(Ne), using the
[Guruswami–Sudan algorithm](https://eccc.weizmann.ac.il/eccc-reports/1998/TR98-043/index.html).
Extend tuples one column at a time, retain their exact common supports,
and discard tuples with support below A. There are at most Lambda tuples
at every step and at most Lambda choices for the new coordinate. Thus
combination uses O(width*Lambda²*N) field comparisons after evaluations;
it does not enumerate a product exponential in the width. Decoding and
evaluation are polynomial-time, with expected polynomial time if randomized
factorization is used. F7 must include this cost and any imposed timeout.
F3 does not itself extract the received words from a Merkle root.

## 3. Permutation constraints imply copy constraints

Index routed cells by a=(r,j), with label lambda_a=k_j g^r and recovered
value w_a=W_j(g^r). Let sigma map cells to the next cell in their copy
cycle, so the fixed sigma polynomial evaluates to lambda_{sigma(a)}.
For a fixed W in L_W, define formal polynomials in two indeterminates:

\[
 U_W(b,c)=\prod_a(c+w_a+b\lambda_a),\qquad
 V_W(b,c)=\prod_a(c+w_a+b\lambda_{\sigma(a)}).
\]

If the assignment violates a copy constraint, U_W-V_W is nonzero. To see
this, suppose the products are equal. Unique factorization matches their
linear factors. Each factor is monic in c, so no nontrivial unit remains;
distinct label coefficients identify the matched cells. Matching label
lambda_b gives w_b=w_{sigma^{-1}(b)}. These equalities force constancy
around every copy cycle, contrary to the violation.

Put M=37n. The nonzero difference has total degree at most M, so its
probability of vanishing at independent uniform (beta,gamma) in K² is at
most M/Q. Also, any denominator factor vanishes with probability 1/Q:
for fixed beta it excludes one gamma. Union over M cells and L_W yields
the following bound for either a denominator zero or a false product test:

\[
 \epsilon_{\rm perm}=2\Lambda M/Q=\Lambda\,74n/Q.           \tag{2}
\]

This bound holds conditional on every prefix before beta,gamma. It includes
degenerate challenge values. It does not rely on the honest prover's check
for zero denominators.

It remains to derive the product test from the checked constraints. On
each row, let N_j,D_j be the chunk products, for chunk sizes 8,8,7,7,7.
Let A_0=Z, A_1,...,A_4 be the partial products, and A_5=Z(gX). The ten
scalar chunk constraints assert both F coordinates of

\[
 A_{j-1}N_j-A_jD_j=0,\qquad 1\le j\le5.                  \tag{3}
\]

The two boundary coordinates assert L_0(X)(Z(X)-1)=0, where
L_0(X)=n^{-1}sum_{i=0}^{n-1}X^i. At X=1 they give Z(1)=1.
Outside the denominator event, (3) gives each successive accumulator as
the preceding one times N_j/D_j. Traverse every chunk of every row of H,
ending again at Z(1). The resulting identity is U_W(beta,gamma)=V_W(beta,gamma).
No division by an accumulator is needed. Outside the false-product event,
the recovered assignment therefore satisfies all registered copy constraints.

## 4. Two scalar combinations retain every row constraint

After beta,gamma, let c_0(X),...,c_{J-1}(X) be the twelve scalar
permutation/boundary constraints followed by G filtered gate constraints.
They lie in F[X]. The implementation's Horner combinations are

\[
 C_l(X)=\sum_{j=0}^{J-1}c_j(X)\alpha_l^{J-1-j},\quad l=0,1. \tag{4}
\]

For each candidate in L_WA that violates a scalar constraint on H, select
the first violating row in the registered row order. This selection occurs
before alpha_0,alpha_1. At that row, (4), as a polynomial in alpha_l, is
nonzero with degree at most J-1. The two independent base-field challenges
both make it zero with probability at most min(1,(J-1)/q)². Hence

\[
 \epsilon_{\rm comb}=\Lambda\min\{1,(J-1)/q\}^{2}.         \tag{5}
\]

There is no factor n: one predetermined violating row suffices per
candidate. There is no squared list size: both combinations test the same
candidate from a list fixed before both challenges. This statement includes
accumulators chosen adaptively after beta,gamma.

The filtered gate vector is a sum over gate types, padded to G slots.
For gate index i in a selector group, its filter is the product of j-s
over other indices j in that group, with the additional factor
UNUSED_SELECTOR-s when there is more than one group. At a row selecting
i, this filter is nonzero. Every other gate's filter is zero: another
index in the active group includes i-s, and an inactive group includes
UNUSED_SELECTOR-s. Thus a zero filtered vector at that row is equivalent
to all constraints of its selected gate being zero.

## 5. DEEP identities with the F2 degree slack

All degree counts below concern arbitrary recovered polynomials, including
adversarial candidates. Fixed polynomials have degree at most n-1<=e.
The identity label k_j X has degree one. Each permutation factor therefore
has coordinate degree at most e. A chunk of at most eight factors,
multiplied by an accumulator of degree at most e, has degree at most 9e.
The boundary has degree at most (n-1)+e<=2e. Substitution X->gX does not
increase degree.

For a gate of total degree delta and filter degree s, substitution gives
degree at most delta*e+s*(n-1)<=9e. Local constants count as indeterminates
here; they are not degree-zero quantities after substitution. Consequently
deg C_l<=9e.

For h=t+2 with 8h<=n, the nine quotient offsets are
0,n-h,...,7(n-h),7n. With recovered chunks T_{l,j}, define

\[
 T_l(X)=\sum_{j=0}^{8}X^{o_j}T_{l,j}(X),\qquad
 R_l(X)=C_l(X)-(X^n-1)T_l(X).
\]

The largest offset is 7n. Therefore

\[
 \deg T_l\le7n+e,\qquad
 \deg R_l\le\Delta:=\max\{9e,8n+e\}.                    \tag{6}
\]

The maximum matters: for e=n-1 the second term is larger. The honest
quotient degree bound is not a bound on an adversary's recovered chunks.

For each tuple in L_WAT, the pair R_0,R_1 is fixed before zeta. If at least
one is nonzero, choose the first such polynomial. Sampling zeta uniformly
outside H union D hits one of its roots with probability at most
min(1,Delta/(Q-n-N)). Union over that list gives

\[
 \epsilon_{\rm deep}=\Lambda\min\{1,\Delta/(Q-n-N)\}.     \tag{7}
\]

There is no extra factor two: simultaneous acceptance requires a root of
the selected nonzero residual. By F1, the claimed raw and shifted openings
are actual evaluations of this same recovered tuple and the fixed columns
are the registered polynomials. The verifier's two quotient checks are
therefore precisely R_0(zeta)=R_1(zeta)=0. Outside the event in (7), both
are polynomial identities. Evaluating them on H gives C_0=C_1=0 there.
Outside (5), every scalar constraint vanishes on every trace row.

**Extension coordinates.** The permutation implementation retains pairs
(a_0,a_1) and multiplies them as
(a_0 b_0+w a_1 b_1, a_0 b_1+a_1 b_0), with theta²=w for the fixed
quadratic nonresidue. On H these pairs describe K. At zeta in K they
describe K tensor_F K, not a single collapsed native K value. This algebra
can have zero divisors, but the argument never divides in it. Its use is
only to evaluate the two F-coordinate polynomials. Both coordinates appear
in the scalar constraint list. Division in Section 3 occurs solely on H,
in the field K, outside the charged denominator event.

## 6. Algebraic extraction theorem

In the public-coin experiment of Section 2, with a well-formed registration,
there is a bad event of probability at most

\[
 \epsilon_{F3}=\min\{1,
     \epsilon_{\rm perm}+\epsilon_{\rm comb}+\epsilon_{\rm deep}\}. \tag{8}
\]

Outside that event, **every** F1–F2-compatible raw tuple whose two quotient
checks accept gives, by W_j(g^r), a satisfying assignment to all registered
gate and copy constraints. In particular, its public-input gate contains
the verifier's digest of x. Proof: (7) gives both identities; (5) gives
all scalar constraints; selector isolation gives the gate constraints;
and (2)–(3) give the copy constraints.

Each event is defined over its full prechallenge list, with a probability
bound conditional on every history preceding that challenge group. Thus
the union bound applies even though later lists depend on earlier coins.
We do not condition any challenge on the absence of a previous or future
bad event, on a particular recovered tuple, or on eventual acceptance.
The universal good event permits the tuple to be selected after F2 finishes.
Adding F2's failure terms is another union bound, not conditioning on F2
success. Adaptive oracle trials and grinding costs are still F5's work;
they do not reduce (8).

## 7. Exact public inputs: a separate hash reduction

The native verifier compares the transmitted public-input vector to the
expected vector x and checks its arity. It computes h=H_PI(x). The circuit's
public-input gate constrains four wires to h. Circuit construction also
hashes its ordered internal public targets and connects that digest to
those four wires.

Let x' be the ordered public-target values projected from the extracted
assignment. Well-formedness and the gate/copy conclusions give
H_PI(x')=H_PI(x). They do **not** imply x'=x as an algebraic identity.
If x' differs, the extractor outputs a fixed-arity collision (x,x'). Thus,
under a collision-resistance bound epsilon_PI for this concrete hash and
the resulting extractor's resource budget, the exact-input conclusion has
error at most epsilon_F3+epsilon_PI. For an externally fixed target x,
a suitable second-preimage bound suffices instead.

In the pinned configuration H_PI is Poseidon. Its security is separate
from the external Keccak random-oracle model. No random-oracle theorem for
concrete Poseidon or numerical bound for epsilon_PI is established here.
The assumption is explicit; a numerical complete security claim must
budget it in F7. This is not the separate recursive-hash idealization:
there is no recursive proof verifier in the standalone theorem. F8–F9 must
still validate the ordered projection and the native/in-circuit hash
correspondence for the actual registration.

## 8. Implementation correspondence and closure scope

The reference is the 221-file source manifest in
[Foundation v1](results/plonky2-foundation-v1-source.json), not an unpinned
upstream revision. The accompanying arithmetic checker can compare every
file to that manifest. The inspected source supports the following map:

| Argument | Pinned source under `plonky2/src`, unless stated otherwise |
| --- | --- |
| Supported shape and declared degree cap | `terminal_zk/algebra.rs`: `validate_common` |
| Five chunks, two coordinates, boundary and shift | `algebra.rs`: `Permutation::products`, `constraints`, `mul` |
| Twelve coordinates then G gate slots, Horner order | `algebra.rs`: `combine`, `eval_constraints` |
| Nine overlapping chunks and final offset 7n | `algebra.rs`: `reconstruct_quotient_with_overlap` |
| Two quotient equations, expected inputs and hash | `terminal_zk/mod.rs`: `verify_prepared` |
| Prefix order and field of each challenge | `mod.rs`: `prefix`, `permutation_challenges`, `quotient_challenges`, `deep_challenge` |
| Filter isolation and degree | `gates/gate.rs`: `compute_filter`, `eval_filtered`; `gates/selectors.rs` |
| Slotwise sum over gate types | `plonk/vanishing_poly.rs`: `evaluate_gate_constraints` |
| Distinct label cosets | `field/src/cosets.rs`: `get_unique_coset_shifts` |
| Copy partition and public hash wiring | `plonk/circuit_builder.rs`: `sigma_vecs`, public-input construction in `build` |
| Public hash coordinates | `gates/public_input.rs`: `PublicInputGate` |

The source rejects bounded DEEP sampling on exhaustion. Conditional on
successful uniform sampling, its target set matches Section 5; proving that
oracle distribution and handling aborts are F5/completeness obligations.
The source's gate-degree metadata and builder conventions are evidence
about construction, not replacements for the well-formedness premises.

The [checker](tools/check_foundation_algebra_f3.py) and
[certificate](results/plonky2-foundation-v1-algebra-certificate.json) retain
the fixed F2 arithmetic example. They do not search parameters or approve
a security level. The illustrative G=123 is explicit, not a certification
of an application registration. The general theorem uses the actual G.

F3 is closed as (8) and the explicit exact-input hash reduction. Remaining
gaps are F4's acceptance-to-agreement implication, F5's commitment/ROM
interface, F6's joint simulation, F7's assembled budgets, F8's complete
implementation correspondence, and F9's application compiler/projection.
None is discharged by this algebraic proof. Next: close F4 without changing
the architecture or optimizing the parameters.
