# Standalone wrapper foundation, version 1

Status, 2026-12-08: architecture selected; F1 and the public-coin F2–F4
reductions are proved, with classical-ROM compilation in F5 and single-attempt
programmable-ROM joint ZK in F6. F6 includes an approximately 2^-109.79
denominator-abort term at n=8192; it does not certify 128-bit privacy. Exact
public-input binding in F3 has an explicit Poseidon collision-resistance
premise. F7 assembles the [fixed-profile mathematical theorem](PLONKY2_FOUNDATION_V1_THEOREM.md)
and resource accounting; its concrete implementation instantiation is open.
The [general first-layer statement](PLONKY2_FOUNDATION_V1_GENERAL.md) includes
a parameter-uniform decoder proof, and the [PI correspondence proof](PLONKY2_FOUNDATION_V1_PI_BINDING.md)
establishes the hash-gadget implication and exact-input reduction.
Its fixed-profile ROM/algebra bound at
2^64 calls is about 2^-37.13, plus a separate PI binding term for exact
inputs. No numeric PI bound or 128-bit security claim is established.
The [verifier/prover correspondence](PLONKY2_FOUNDATION_V1_VERIFIER.md) and
[direct compiler projection](PLONKY2_FOUNDATION_V1_COMPILER.md) are proved
under the stated registration, arithmetic and public-interface premises.
Application integration remains open. A [concrete worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md)
now satisfies the complete F7 numerical profile, with registration and
relation-projection premises proved for a multiplication/sum relation.
It does not instantiate the ZisK application. The target is the first wrapper of the direct ZisK
verifier, not the outer verifier of the existing recursive chain.
This document governs the foundation work. Earlier protocol notes are draft
supporting material; only the F1–F7 arguments establish the scoped theorem.
No proof-size or runtime target is a prerequisite for this version.

The first deliverable is one zero-knowledge argument of knowledge for a
registered circuit. Applying that circuit to the ZisK verifier is a separate
compiler-correspondence obligation. Our own recursive compression stages are
outside this version. Capacity assumptions are also outside its first theorem.

## 1. Frozen architecture

Use the implemented `terminal_zk` protocol directly as the sole wrapper.
The name "terminal" identifies existing code; no preceding wrapper proof is
required. Select `Batching::Affine` and `FixedColumns::Derived`. Keep the
current arithmetic, masking, challenge order, and canonical encoding while
reviewing their proofs. A mathematical correction is permitted, but it must
be recorded as a protocol revision with all affected obligations reopened.

The source reference is the preserved geometry checkpoint, SHA-256
`55729763d68924e4d351b0c47c5ee7b510062b06d85311b53e1f191ed8358e49`.
[Source manifest](results/plonky2-foundation-v1-source.json) pins the complete
backend source tree and records the comparison with the current worktree.
It is a source reference, not a security endorsement.

The construction uses Goldilocks F, its quadratic extension K, a trace subgroup
H of size n, and a disjoint evaluation coset D of size N=n*2^rate_bits.
Write q=|F| and Q=|K|=q^2. The registration fixes the field representation,
domain ordering, circuit, public-input arity, fixed polynomials, and all
protocol parameters. It is trusted input to verification. An application
that authenticates it cryptographically must separately account for that
authentication mechanism.

The circuit profile has 135 wire columns, 37 routed columns, no lookups, and
two quotient combinations. Its gate set must satisfy the registered degree
conditions. There are c constant/selector columns, with c<=55, and 37 sigma
columns. The permutation protocol uses one pair of challenges in K and five
chunks of routed columns of sizes 8,8,7,7,7. It commits the two F coordinates
of the grand product and four partial products: ten columns in total.

Append 32 ordinary random rows and 240 adjacent pairs. Each routed pair has
one independent shared random value and an explicit isolated copy edge.
These 512 rows are included before padding to n. Retain both extension
coordinates in permutation and quotient identities. The two quotient
combination challenges lie in F. For query count t<=15, let h=t+2 and require
8h<=n. Each quotient has nine overlapping chunks, with offsets
0,n-h,2(n-h),...,7(n-h),7n. There are eighteen quotient columns.

Commit an independent polynomial R uniform in K[X] of degree below d_0.
Its two F coordinate columns live in the quotient tree but have no DEEP
opening. The ordinary wire, accumulator, and quotient-chunk polynomials
have honest degrees below n. The three private initial trees use four
independent F salts per row. Fixed polynomials are supplied by the trusted
registration and evaluated directly; they have no private commitment.

There are m=c+200 raw columns, in this order: c+37 fixed columns, 135 wires,
ten accumulator coordinates, and eighteen quotient chunks. There are m+2
opening claims: every raw column at zeta, followed by the two grand-product
coordinates at g*zeta, where g generates H. Thus batching contains
2m+2=2c+402 raw and divided-difference words, padded with zeros to 512.
This formula replaces the hard-coded 414 words in the older c=6 note; it
also covers the measured c=19 profile, which has 440 words.

Nine equal-degree levels use

    C(f,g)(x) = g(x) + (u + nu*x)*(f(x) + theta*g(x)).

Every level draws a fresh uniform triple (theta,u,nu) in K^3, shared by all
pairs at that level. A final independent pair in K^2 combines the output P
with the mask as U(x)=R(x)+(u+nu*x)*P(x). The order of raw words, opening
claims, zero padding, and adjacent pairs is fixed by the registration.

For fold arities r_i=2^b_i, the domain becomes D_{i+1}=D_i^{r_i}.
Interpolate each parent fiber in the monomial basis in x. Combine its r_i
coefficient words through b_i affine levels evaluated at the child coordinate
y=x^{r_i}. Use the smallest d_0>=n+10 for which every step of
d_{i+1}=d_i/r_i+b_i is integral. Each strict degree d_i must be below its
domain size. The final message contains exactly d_s coefficients.

Use the existing separate external tagged hash transcript. Its mathematical
model is a classical 256-bit random oracle, with 200-bit Merkle digests.
Registration, statement, proof nonce, tree, position, and role are bound by
canonical encodings. The prover samples a 256-bit nonce. Field sampling uses
the registered bounded rejection procedure, with rejection on exhaustion.
Sample zeta outside H union D. Work and query roles are separate; each trial
binds the same complete prefix and trial index. Query positions are independent
uniform samples from D with replacement. All attempts, including speculative
and abandoned attempts, enter the adversary's budget.

The prover publishes one completed packet or a common failure result. The ZK
experiment does not expose intermediate proofs, private oracle traffic,
timing, or private diagnostics. These are the observer restrictions of the
theorem, not claims about a deployment's side channels.

The protocol family is frozen here. F7 establishes admissibility of the saved
numerical profile under its registration and gate-slot premises, with explicit
adversary budgets and errors. This is not deployment approval or a 128-bit
claim. A small size or successful verification cannot establish security.
The 37 KB recursive baseline remains a separate experiment.

## 2. Relation, assumptions, and intended claims

Fix a concrete arithmetic relation R_C(x,w) with ordered public input x.
Define it using gate equations, copy constraints, and the intended public
target values, not by the honest witness generator. For ZisK, the eventual
compiler projection must map satisfying assignments to witnesses for the
registered extended R1CS and preserve its statement encoding and fixed key.
Correctness of ZisK execution is a further consequence of ZisK's security;
the wrapper theorem alone proves its registered circuit relation.

The current public-input gate checks a concrete Poseidon digest. Therefore
exact-input extraction has a separate collision/second-preimage binding
term. Treat that function as fixed arithmetic inside the relation; do not
replace its in-circuit evaluation by the external random oracle. Instantiating
the external oracle with tagged Keccak is the usual ROM instantiation step.
There is no recursive-hash hypothesis in this standalone theorem.

For completeness, specify the honest prover's failure probability, including
permutation denominators, bounded rejection, and bounded grinding. For ZK,
construct a simulator given only the public registration and x, with the same
packet/failure interface and the stated oracle access. Its advantage must
include all abort and programming-conflict terms. For knowledge soundness,
construct an extractor from an arbitrary producer's computation and oracle
log, with explicit runtime and query costs, that returns w satisfying R_C(x,w)
except with the claimed probability.

The intended soundness bound has the form

    Pr[accept and extraction fails]
      <= epsilon_Merkle + epsilon_PI + sum_r U_r * epsilon_r.

Here epsilon_PI is the exact public-input binding term. Each U_r counts all
activated groups for a specified challenge round; each epsilon_r is a bound
for the corresponding bad predicate at a fixed prefix. The joint work/query
group has its own coefficient. These quantities must be defined before the
bound is asserted. A coefficient exponent alone is not a security level.

The first theorem must obtain list and affine-combiner bounds from finite
Johnson-regime results. The later capacity theorem may replace only the
identified decoding and combiner lemmas, stating finite domains, degree
bounds, generator, quantifiers, common-support loss, list sizes, decoder
runtime, and exceptional-set probabilities explicitly. Numerical constants
needed for a size goal are not consequences of the word "capacity".

## 3. Proof obligations and current status

"Proved here" means that a full argument is present below for the exact
stated lemma. It does not close dependent obligations. "Draft" means existing
notes supply an argument that has not completed this foundation review.
"Open" identifies a deliverable not yet supplied for this version.

| ID | Obligation | Status and required evidence |
| --- | --- | --- |
| F1 | Honest degree schedule and deterministic opening transfer | Proved here in Section 4; code correspondence still belongs to F8. |
| F2 | Simultaneous affine inversion at every level | Closed as a public-coin reduction in [F2 proof](PLONKY2_FOUNDATION_V1_AFFINE.md). Includes exact finite bounds, shared challenges, mask level, designated sets, degree slack, conditioning, and a checked 17-application example. ROM compilation remains F5. |
| F3 | Algebraic extraction from compatible raw lists | Closed as a public-coin implication in [F3 proof](PLONKY2_FOUNDATION_V1_ALGEBRA.md). Retains the F2 degree slack, prefix-fixed lists, both coordinates, selectors, and finite errors. Exact inputs use an explicit Poseidon collision reduction; registration semantics remain F8–F9. |
| F4 | Weighted FRI acceptance | Closed for fixed received words in [F4 proof](PLONKY2_FOUNDATION_V1_ACCEPTANCE.md). Gives exact path weights, finite fold/batch losses, and the joint work/query bound with a conditional adaptive trial lemma. Establishing frozen words and fresh oracle groups remains F5. |
| F5 | Commitment and Fiat–Shamir compilation | Closed for one trusted well-formed registration in the classical ROM in [F5 proof](PLONKY2_FOUNDATION_V1_FIAT_SHAMIR.md). Proves frozen-word extraction, bounded-rejection laws, adaptive group accounting, schedule-dependent root counts, and native verification call caps. Concrete total budgets remain F7; full code correspondence remains F8. |
| F6 | Joint ZK of wires, accumulators, quotient, and FRI | Closed in the [single-attempt programmable-ROM proof](PLONKY2_FOUNDATION_V1_ZERO_KNOWLEDGE.md), for the honest masking interface and atomic packet/common failure. Includes denominator abort, bounded samplers/grinding, and oracle programming. Error is at most 37n/q² + epsilon_eval + Q_pre/2^256 + Q_post/q^4, with epsilon_eval < 2^-139 for t<=15. At n=8192 the denominator term is about 2^-109.79; this does not certify 128-bit privacy. F8–F9 must establish the application/interface conditions. |
| F7 | Standalone theorem and concrete instantiation | Mathematical composition, a [matching worked registration and its relation-check cost](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md), and the [atomic interface](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md) instantiate the worked theorem with its explicit PI term. The [general theorem](PLONKY2_FOUNDATION_V1_GENERAL.md) supplies parameter-uniform decoding. At 2^64 calls the worked ROM/algebra bound is about 2^-37.13; exact inputs require the PI advantage at the full reduction budget. The numeric Poseidon advantage and full application integration remain open. |
| F8 | Implementation correspondence | Source-level implications proved: [builder](PLONKY2_FOUNDATION_V1_REGISTRATION.md), [PI hash](PLONKY2_FOUNDATION_V1_PI_BINDING.md), [both verifier APIs and honest prover](PLONKY2_FOUNDATION_V1_VERIFIER.md). The [compiler proof](PLONKY2_FOUNDATION_V1_COMPILER.md) discharges gate and target-usage premises for the specified direct lowering. The worked registration is authenticated and its [packet/common-failure boundary](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md) is implemented and proved. The full source entry point still needs integration. |
| F9 | Direct ZisK compiler/application instance | The [full-source statement/witness projection](PLONKY2_FOUNDATION_V1_COMPILER.md) is proved. The preserved entry point selects 80 routed wires and stock blinding, incompatible with the foundation's 37-wire terminal path. Construct/authenticate the correct registration before claiming an instance; its row count is not the old 524,288-row measurement. No synthetic substitute establishes this application claim. |

Supporting drafts: [affine analysis](PLONKY2_AFFINE_TERMINAL_ARGUMENT.md),
[ROM extraction](PLONKY2_TERMINAL_KNOWLEDGE.md),
[joint privacy](PLONKY2_TERMINAL_PRIVACY_AUDIT.md), and
[transcript simulation](PLONKY2_FULL_TRANSCRIPT_ZK.md).
They contain historical parameters and unresolved correspondence statements;
only explicitly imported, checked claims become part of this version.

The finite affine result is the intended source for F2, not an assumed
capacity result. Its simultaneous interleaving statement explicitly uses
shared challenges and common agreement loss.
[Chiesa, Weissenberg, Yogev and Zheng, v2, Sections 4–5](https://arxiv.org/html/2611.15128v2#S5).

## 4. First checked algebraic lemmas

### Honest degree accounting

An honest raw polynomial has degree at most n-1. Its divided difference at a
correct claimed evaluation is a polynomial of degree at most n-2 (or zero).
An equal-degree affine level raises the maximum degree by at most one.
After nine levels the nonmask batch therefore has degree at most n+8.
The final asymmetric level raises it to at most n+9<d_0. Adding R of degree
below d_0 preserves that strict bound.

For a polynomial G of degree below d_i, its unique residue decomposition is
G(X)=sum_{j=0}^{r_i-1} X^j C_j(X^{r_i}). Since r_i divides d_i, each C_j
has degree below d_i/r_i. On a fiber X^{r_i}=y, the C_j(y) are exactly the
monomial coefficients of the fiber interpolant. The b_i affine levels
increase the bound by at most b_i, giving degree below d_{i+1}. Induction
proves the honest final coefficient count. This establishes degree
completeness only, not the complete verifier's completeness probability.

### Deterministic transfer from common agreements

Fix zeta outside H union D and let z_k be zeta or g*zeta. Because g*D=D,
no z_k lies in D. Let W_j:D->F be the raw received words and let w_k in K
be the claimed opening of word j(k) at z_k. Define

    V_k(x) = (W_{j(k)}(x)-w_k)/(x-z_k),  x in D.

Put B=d_0-10, so B>=n. Suppose a common set S contained in D has |S|>B,
and there exist P_j,Q_k in K[X], each of degree below B, satisfying
P_j(x)=W_j(x) and Q_k(x)=V_k(x) for every x in S. These are hypotheses
about representatives; their existence is the separate F2 obligation.

For every k, the polynomial

    P_{j(k)}(X)-w_k-(X-z_k)Q_k(X)

has degree at most B and vanishes on S. The root bound makes it identically
zero, hence P_{j(k)}(z_k)=w_k. Let conjugation mean coefficientwise q-th
power. Since x and W_j(x) lie in F on S, the conjugate polynomial P_j^(q)
also agrees with W_j there. The difference P_j-P_j^(q) has degree below B
and more than B roots, so it is zero. Thus P_j lies in F[X].

If W_j is a fixed registered polynomial evaluated on D, that polynomial has
degree below n<=B. Its difference from P_j has degree below B and vanishes
on S, so the recovered representative is exactly the registered polynomial.
The same argument identifies every zero-padding representative with zero.
This proof is deterministic, allows adversarial words and claims, and has
no random-oracle, capacity, or recursion assumption.

The argument deliberately assumes |S|>B. Replacing this by a fractional
agreement slogan would leave a missing root-count hypothesis. F2 must produce
such a common S after every charged agreement loss. It must do so with raw
lists fixed at their required transcript prefixes; F1 does not establish
those probability or conditioning claims.

## 5. Closure and change discipline

The mathematical foundation is closed only after F1–F7 are closed together,
with no unsupported lemma disguised as a parameter choice. The implementation
is covered only after F8, and the direct application only after F9. No stage
inherits closure merely from successful proof generation or a passing test.

For every later change, record: the exact changed protocol or implementation
step; affected lemma IDs; the updated argument or explicit equivalence proof;
changed assumptions and numerical bounds; and relevant implementation checks.
Keep the previous closed version intact until the new version passes those
requirements. Serialization, transcript ordering, masks, degree schedules,
and challenge reuse are security-relevant changes even when described as
optimizations. Pure implementation optimizations require correspondence
evidence, but need not change a theorem if the protocol is identical.

Next work: construct the direct application's foundation registration and
connect its statement/target mapping to the packet boundary. The source
proofs do not make the preserved stock entry point foundation-compatible.
Instantiate the general first-layer theorem on the direct ZisK verifier;
a small worked registration may support this task but cannot replace it.
Preserve the F1–F7 arguments and immutable arithmetic certificates.
Do not launch geometry searches, benchmarks, or proof-size optimization while
these foundational obligations remain under review. If a step fails, record
the specific failed hypothesis and make the smallest justified correction.
