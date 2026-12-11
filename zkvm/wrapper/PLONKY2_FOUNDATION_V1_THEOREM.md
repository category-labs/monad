# F7: the standalone theorem and its resource budgets

**Instantiation status:** open for the implemented application. The numerical
profile below now has a [concrete worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md)
with proved registration/projection premises and a complete relation-check
cost. Its [atomic packet interface](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md)
is implemented with a pathwise proof. It is a multiplication/sum relation,
not the direct ZisK verifier. The
[general first-layer theorem](PLONKY2_FOUNDATION_V1_GENERAL.md) separates
the parameter-uniform argument from this worked example. The
[PI note](PLONKY2_FOUNDATION_V1_PI_BINDING.md) proves the hash-gadget
implication, specifies the exact collision game, and records the missing
quantitative hash bound. This is not a completed implemented ZisK theorem.

This note assembles F1–F6 for the frozen affine, derived-fixed wrapper.
It proves a conditional standalone argument-of-knowledge theorem and a
single-attempt ZK theorem. It does not change the protocol or search parameters.
The external hash is a classical programmable random oracle. No capacity
assumption or recursive-hash assumption enters this theorem.

The numerical result has two distinct limits. At 2^64 total external-oracle
calls, the ROM/algebra extraction-failure bound is about 2^-37.13, before
public-input binding. The ZK bound is about 2^-109.79, dominated by F6's
denominator abort. These are failure bounds under specified budgets, not
a claim of 128-bit security or measured attack costs.

## 1. Registration, relation, and experiment

Fix an immutable, trusted registration C satisfying the complete
well-formedness conditions in [F3](PLONKY2_FOUNDATION_V1_ALGEBRA.md), the
honest-mask interface in [F6](PLONKY2_FOUNDATION_V1_ZERO_KNOWLEDGE.md), and
the finite degree/domain/combiner inequalities in F1–F4. These are explicit
premises about C, not conclusions obtained by parsing its metadata. In
particular, the selected gate equations, copy cycles, public-target
projection, and in-circuit public-input hash must implement the declared
relation. F8–F9 must establish these premises for the application.

Write R_digest(x,w) for the registered gate/copy relation with public-input
gate value H_PI(x). The projected ordered public targets x'(w) must be
connected to a circuit computing that same fixed-arity H_PI. Define
R_exact(x,w) = R_digest(x,w) AND x'(w)=x. The registered H_PI is concrete
Poseidon. It is not the external oracle, and its numerical collision
security is not proved here.

This theorem instantiates exactly the saved F2–F6 domain/degree/query profile:

| Quantity | Fixed value |
| --- | --- |
| Base field q | 2^64 - 2^32 + 1 |
| Extension K, order Q | Quadratic over F, Q=q² |
| Trace n; original evaluation domain N | 8192; 16777216 |
| Fold bits; domains | (4,3); (16777216,1048576,131072) |
| Strict degrees | (8256,520,68) |
| Queries t; work bits w | 13; 32 |
| Raw inclusive recovered degree e | 8245, including F2's degree slack |
| Common raw agreement A; list bound Lambda | 420148; 180 |
| Final path threshold tau | 410757610329 / 16384000000000 |
| Quotient overlap h | 15 |
| Gate slots for the numerical illustration | G_gate<=123, hence J<=135 |

The domain, degree, query, and masking parameters in this table are fixed
throughout the theorem. Registrations may vary within the stated circuit
conditions. The decoder constants below are certified for this profile;
this note does not approve a different profile by extrapolation.

The last row is established for the concrete worked registration, but is
not yet an audited ZisK foundation gate count. The symbolic theorem uses actual J=G_gate+12. Numerical rows
using 123 apply only to registrations satisfying that additional bound.
The number c of constant/selector columns may be any supported c<=55.
The measured 37 KB recursive proof is not this standalone instance.

An arbitrary classical producer A chooses a statement and packet adaptively.
The experiment runs one final verification. The extractor sees A's complete
external-oracle log and the verifier's log; it does not rewind A. All caps
below are deterministic caps fixed before execution, including speculative,
abandoned, auxiliary, and final-verification activity. In particular, a
work-index limit for one prefix does not bound the number of prefixes.

Use M and U_perm,U_comb,U_deep,U_batch,U_0,U_1,U_trial as defined in F5.
Let G_groups be their sum. R bounds total raw external-oracle calls, so
M+G_groups<=R: Merkle calls and group-activating calls have disjoint types.
B_log bounds the total bytes in their inputs and responses. T_A includes
the producer's computation and input/output work. Registration construction
is outside the per-proof cost but any oracle activity exposed to A belongs
in the experiment's budgets.

## 2. Completeness and zero knowledge

For an honest permitted witness to R_exact, the prover's packet verifies
unless a cryptographic abort occurs. Put

    rho=(2^64-q)/2^64,  eta=(n+N)/Q,  W=128*2^w.

F1 supplies honest degree completeness. F6 proves that all accumulator and
quotient assertions hold for a satisfying trace with nonzero denominators.
F5 supplies the exact bounded-sampler laws. Independence of fresh work
addresses gives the final term in

    epsilon_complete <= 37n/Q + 122*rho^8 + eta^8 + (1-2^-w)^W
                     <= 37n/Q + 122*rho^8 + eta^8 + exp(-128).       (1)

The coefficient 122 is the saved 80+6*(4+3) coordinate-sampler cap.
It includes all DEEP candidates. Their exhausted-coordinate and excluded-
point events are bounded separately by a union bound. No PI collision
assumption is needed for completeness. OS errors, invalid custom witness
generators, memory exhaustion, and timing are outside this cryptographic
experiment, as specified by F6.

For one atomic attempt returning a packet or common failure, F6 constructs
a witness-independent simulator S with fresh-input oracle programming. For
every observer with Q_pre prior and Q_post subsequent oracle queries,

    Adv_ZK <= 37n/Q + epsilon_eval
              + Q_pre/2^256 + Q_post/q^4,       epsilon_eval < 2^-139. (2)

The full coefficient epsilon_eval is evaluated by the F6 checker, not
replaced by an independence assumption about separate openings. Equation
(2) covers joint wire/accumulator evaluations, both quotient kernels, all
FRI disclosures, salted authentication, bounded challenges/work, and
programming conflicts. Bounded sampler and work failures are reproduced
by S; adding their probabilities again to (2) would double count them.

For Q_pre,Q_post<=2^64, (1) and (2) are each below 2^-109. Their dominant
term is approximately 2^-109.79055. A smaller failure bound might be true,
but these proofs do not establish it. No restart policy, multi-attempt
privacy budget, timing channel, or diagnostic channel is approved here.

## 3. Knowledge theorem

Let delta_perm,delta_comb,delta_deep be F3's coefficients, with

    delta_perm = Lambda*74n/Q,
    delta_comb = Lambda*min(1,(J-1)/q)^2,
    delta_deep = Lambda*min(1,max(9e,8n+e)/(Q-n-N)).

Let delta_batch,delta_0,delta_1 be the exact finite per-group sums in the
F2 certificate. Define delta_trial=2^-w*tau^t. Let

    epsilon_ROM = [M(M-1)/2 + M(2M+5G_groups)]/2^200
                + U_perm*delta_perm + U_comb*delta_comb
                + U_deep*delta_deep + U_batch*delta_batch
                + U_0*delta_0 + U_1*delta_1 + U_trial*delta_trial.   (3)

For every permitted A there is a straight-line randomized extractor E,
described below, such that

    Pr[Verify accepts AND E fails to return w with R_digest(x,w)]
        <= min(1, epsilon_ROM + epsilon_dec).                      (4)

Here epsilon_dec is solely the explicit decoder cutoff probability from
Section 5. Without a cutoff the extractor is Las Vegas, has expected
polynomial running time, and epsilon_dec=0.

For a specified adversary class charging preprocessing and hash-dependent
advice, define Adv_PI(T,S) as the maximum probability of finding distinct,
registered-arity vectors with equal H_PI digest using computation at most
T and memory at most S, in the reduction's field/RAM model. Its algorithm
may use independent randomness, including a simulated external RO.
Without such a class and work convention for the fixed unkeyed hash, use
the actual collision-success probability of the reduction in the
[PI note](PLONKY2_FOUNDATION_V1_PI_BINDING.md), rather than a purported
nontrivial universal resource-only bound.
For an externally fixed target x, one may instead use the corresponding
second-preimage advantage. Then

    Pr[Verify accepts AND E fails to return w with R_exact(x,w)]
        <= min(1, epsilon_ROM + epsilon_dec + Adv_PI(T_E,S_E)).     (5)

The bounds concern the joint event, not failure conditional on acceptance.
For producer acceptance probability p>0, conditional extraction failure
is at most the right-hand side divided by p. No minimum p is hidden in
the statement. There is no factor from repetition or rewinding.

To prove (4), apply F5's frozen-word lemma outside its positioned collision
and late-preimage event. Its first-touch group argument applies F2–F3
without conditioning on eventual acceptance. F4 says that either a compatible
raw tuple exists, or the accepting packet realizes a low-agreement trial.
Every compatible tuple belongs to the raw lists enumerated by E. On the
remaining good event F3 makes it a satisfying gate/copy assignment. The
finite decoder below returns every such tuple unless its cutoff occurs.
Union over these events gives (3)–(4). Neither a bounded field-sampling
abort nor F6's honest denominator failure is added to soundness: the former
rejects; F3 already accounts for malicious permutation exceptions.

For (5), scan the extracted candidates and return an exact assignment if
one exists. If there is a digest assignment but none is exact, its projected
x' differs from x and has the same registered digest. Output (x,x') as a
PI collision. This is one reduction, not Lambda separately guessed attacks.
Its resources include decoding, log handling, and relation checks. F6's ZK
simulator is a separate experiment and is not invoked by this reduction.

## 4. Concrete adversary budgets

For the saved example with G_gate<=123, the largest coefficient is
delta_trial, approximately 2^-101.13213. The other exponents are:

| Group | log2(coefficient), rounded |
| --- | ---: |
| Permutation | -101.29869 |
| Scalar combinations | -106.37597 |
| DEEP | -104.32892 |
| Batch | -115.66992 |
| Fold 0 | -116.90923 |
| Fold 1 | -117.08711 |

Since M+G_groups<=R, the numerator of the Merkle term is at most
(5/2)R². Indeed, dropping -M/2 and substituting G_groups<=R-M gives
5MR-(5/2)M² <= (5/2)R². The group sum is at most R*delta_trial.
Thus the prior total-call cap alone proves

    epsilon_ROM + epsilon_dec
      <= (5/2)R²/2^200 + R*delta_trial + epsilon_dec.               (6)

| Total call cap R | Approximate log2 of the bound (6) |
| --- | ---: |
| 2^32 | -69.13213 |
| 2^40 | -61.13213 |
| 2^48 | -53.13213 |
| 2^64 | -37.13213 |

The checker compares exact rationals and verifies each displayed dyadic
ceiling. These rows exclude Adv_PI. They are alternative experiment budgets
for the same protocol, not a parameter search or a deployment endorsement.
The main worked budget is R<=2^64. The conservative byte-verification cap
is 3954 calls, included in R; a producer-only cap can be chosen as R-3954.
These bounds do not imply that an attack achieving them exists.

The theorem does not provide a complete numeric exact-input security level
until Adv_PI is bounded at (T_E,S_E). Assuming collision resistance without
specifying its resource dependence cannot fill that numerical blank.

## 5. An explicit decoder budget

This section makes F3's list-decoding invocation concrete. It is a proof
algorithm, not an implemented extractor or a proposal for a fast decoder.
The interpolation and polynomial-root interfaces are the standard
[Guruswami–Sudan construction](https://eccc.weizmann.ac.il/eccc-reports/1998/TR98-043/index.html)
and [Roth–Ruckenstein expansion](https://ipnpr.jpl.nasa.gov/progress_report/42-153/153F.pdf#page=34).
The conservative counts and cutoff below are derived explicitly.

Decode each of the a=163 private raw columns over F. Fix multiplicity
mu=8 for this analysis algorithm; it is not a protocol parameter. Set

    D=mu*A-1=3361183, ell=floor(D/e)=407,
    C_int=N*mu*(mu+1)/2=603979776,
    V_int=sum_{j=0}^ell (D-e*j+1)=686797212.

Because V_int>C_int, homogeneous Gaussian elimination finds a nonzero
Z(X,Y) supported on i+e*j<=D with multiplicity mu at all received points.
For any degree-at-most-e polynomial f agreeing at A positions,
Z(X,f(X)) has degree at most D and at least mu*A>D zeros with multiplicity.
It is identically zero; therefore Y-f(X) divides Z. This proves that the
interpolation step does not omit a candidate, including singular cases.

Recover all roots by successive coefficient expansion. Normalize away the
largest common power of X, find every root r of Z(0,Y), substitute
Y=r+XY, normalize, and recurse until e+1 coefficients have been obtained.
Check each resulting f by exact substitution and received-word agreement.
Continue coefficient expansion even when a shorter prefix already happens
to be a root; this avoids prematurely discarding other roots with that prefix.

At a node, let r have multiplicity m_r in the nonzero polynomial Z(0,Y).
The substituted polynomial has X-valuation at most m_r, because its term
X^{m_r}Y^{m_r} has a nonzero coefficient. After normalization its specialization
at X=0 has Y-degree at most m_r. Summing these degrees over all children is
at most the parent's specialized degree. Consequently there are at most
ell nodes at each depth and at most

    H_nodes=1+(e+1)*ell=3356123

root-finding invocations per column. Degrees in X stay below
W_poly=D+(e+1)*ell+1=6717306. There are at most ell full candidates; after
checking agreement there are at most Lambda=180, by F3's list bound.

For each univariate root invocation, first compute gcd(p(Y),Y^q-Y).
This squarefree polynomial contains exactly the F-roots, even if p is
inseparable. To split a squarefree product of d>=2 linear factors, draw
a polynomial uniformly modulo that product. Its evaluations at the d
distinct roots are independent uniform F values. Split using the zero
gcd and the two quadratic-character classes. A trial fails to split only
when all evaluations fall into one class. Its probability is

    q^-d + 2*((q-1)/(2q))^d <= q^-2+2*((q-1)/(2q))^2 < 1/2.

Use at most kappa=256 trials at each splitting node. There are fewer than
ell such nodes per root invocation. Fresh private coins and a union bound give

    epsilon_dec <= a*H_nodes*ell*2^-kappa < 2^-218.                 (7)

The cutoff changes only E, not the prover/verifier, and never causes E to
output an unchecked assignment. Without it, expected trials per split
are at most two. Uniform F draws are counted as primitive random operations;
these are field-operation budgets, not a claim of a bounded OS entropy call.

Here are deliberately loose finite operation caps. A primitive field
operation is an F addition, subtraction, multiplication, inversion,
comparison, or uniform draw; K arithmetic is expanded into F operations.
Use schoolbook polynomial operations and long division. Binary exponentiation
uses at most twice the bit length of q multiplications, and Euclidean
polynomial division has a quadratic total degree cost. These give the
following caps, with b=64:

    C_root = 128*kappa*b*(ell+1)^3,
    C_interpolate = 8*(C_int+V_int+N+D+ell+mu+1)^3,
    C_expand = H_nodes*(8*W_poly*(ell+1)^2 + C_root),
    C_filter = 8*(ell+1)^2*W_poly^2 + 8*ell*N*(e+1),
    C_decode = a*(C_interpolate+C_expand+C_filter) + 8*a*Lambda²*N
             = 2937663192160006310489772619336 < 2^102.             (8)

For the interpolation matrix, precompute powers and binomial coefficients
and form its Hasse-derivative rows. Their number, all matrix entries, and
Gaussian elimination fit the displayed cubic cap. For expansion, dense
substitution costs at most 8*W_poly*(ell+1)^2 per node. Exact root checks
and Horner evaluation at all N points fit C_filter. Finally extend tuples
one column at a time, keeping exact common supports. At most Lambda² pairs
are considered per column; F3 bounds surviving tuples by Lambda, independent
of width. Thus no exponential Cartesian-product enumeration is hidden.

Sequential column processing, a dense elimination matrix, depth-first
expansion, retained supports, and candidate coefficients use fewer than
2^65 bytes of decoder workspace for these numbers. This is a conservative
mathematical resource allowance, not practical memory use or a benchmark.
The proof does not assert that this deliberately simple extractor is fast.

## 6. Full reduction, honest-prover, and simulator resources

F5's group simulation fills at most R+464*G_groups<=465R external-oracle
table entries. A batch activation is the largest native field group;
off-path queries are separately charged to R. These private table fills do
not increase the adversary's allowed R, but they count in the reduction cost.

One explicit realization of the frozen-word extractor materializes the
words when roots are first referenced. Each activation names at most five
roots. Together their leaf payloads occupy less than 512N F words, and
their node count is less than 8N. A table keyed by position and digest
permits deterministic balanced-tree lookup. A cutoff position in the oracle
log records which preimages existed at freezing. No inverse-hash operation
or oracle programming is used by E.

Let h_R=1+ceil(log2(466R+1)). Allowing for copying, canonical parsing,
table entries, balanced-tree comparisons, missing-subtree filling, and
word expansion, use the conservative field/RAM overhead

    C_log = 2^17*(B_log+R)*h_R + 2^16*G_groups*N*h_R.              (9)

Here a RAM operation processes at most one byte, bounded-width index, or
field element. Arbitrary-length input processing is charged in B_log.
The constants cover copied group prefixes and fixed-length positioned keys.
Keeping every cached word, log entry, and decoder workspace is bounded by

    S_E <= S_A + |C| + 2^16*(B_log+R) + 4096*G_groups*N
             + 2^65 bytes.                                      (10)

Let C_relation be the cost of checking the registered relation on one
trace, including its concrete public-input hash/projection. It is a function
of the actual registered circuit, not its declared degree alone. Evaluation
of candidate polynomials on H and at the opening points has cap
C_trace=8*Lambda*a*n*(e+1). Therefore a valid reduction resource bound is

    T_E <= T_A + C_log + C_decode + C_trace + Lambda*C_relation.  (11)

Under R<=2^64 and B_log<=2^80, the additional term before relation checks
is below 2^111 primitive operations, and the additional working memory is
below 2^101 bytes, excluding the read-only registration |C|. These enormous
allowances make the polynomial-time claim
explicit. They are not a proposed implementation. A tighter extractor
analysis could improve the PI reduction's budget, but is not presumed here.
If a bit-operation or concrete machine-time PI bound is supplied, it must
first be converted to this model; no unit-cost hash-security estimate is
silently substituted for (11).

For honest generation, the five Merkle trees use at most

    3*(2N-1) + (2*v_1-1) + (2*v_2-1) = 103022587 hash calls.

Adding 976 field-transcript calls, at most 2^39 work trials, 13 query calls,
2472 calls for the encoder's structured verification, and 3954 calls for
byte verification gives at most 549858843890 calls for one generation,
encoding, and verification. Its expectation is at most 4397997298 calls,
using expected work trials <=2^32. Early aborts can only reduce these caps.
They exclude registration construction and count repeated calls conservatively.
Thus R=2^40 already exceeds one capped honest generation/verification; the
2^32 row above is a mathematical adversary budget, not a completeness budget
for the worst-case honest run. Native witness-generator time is not certified.

The F6 simulator uses no witness or private child proof. It samples at most
145n+16h+2d_0+12t=1204748 F elements for synthetic polynomials and opened
salts, a 256-bit nonce, and 3N independent 200-bit initial labels. It then
evaluates a uniform U and runs the native folds and first-success work
search. Its oracle/programming cost is bounded by the honest cap above
plus 3t fresh leaf-table assignments. For a direct dense mathematical
realization, polynomial/evaluation work is below

    2^16*N*(d_0+n+c+1) + 2^12*n*145*(t+4) < 2^55,

and its polynomial/tree workspace is below 2^12*N+8*c*n bytes, for c<=55. Horner evaluation of U
over D, interpolation of fibers of size at most 16, synthetic evaluations
at the opening/query points, and their copies fit these caps. Add
C_public(C,x), the cost of the registered gate expressions, H_PI(x), and
public codec/verifier checks used by S. Its actual cost depends on the gate
implementations, just as C_relation does for E; degree metadata cannot
bound an arbitrary custom gate's runtime. Add input/transcript storage
bounded by 16*(|C|+|x|+1) bytes. Hash calls are charged separately.

These workspace figures exclude the ideal oracle's global table. If that
table is implemented locally, let B_oracle be the total bytes of its distinct
inputs and answers, and V_oracle their count, including observer queries.
An additional 2^10*(B_oracle+V_oracle+1) bytes suffices for its explicit
dictionary. Reading prior queries and maintaining that dictionary also
costs polynomial time in those byte/count budgets. Thus the bound does not
treat an arbitrarily long prior observer log as free local storage.
Grinding is included, not programmed away. No simulator is implemented here.

## 7. Mathematical result and unfinished concrete instantiation

F7 assembles the conditional mathematical theorem (1)–(5), its worked
ROM/algebra budgets, and explicit extraction/simulation resources. The
fixed example is admissible for this theorem under its registration and
gate-slot premises. It is not approved as a 128-bit instance. No numerical
bound for concrete Poseidon at (11) has been established, so the exact-input
result retains Adv_PI; the digest-relation result does not need that term.

The [F8 source implications](PLONKY2_FOUNDATION_V1_VERIFIER.md) cover both
verifier APIs and the honest prover under their registration/interface
premises. The [F9 projection](PLONKY2_FOUNDATION_V1_COMPILER.md) covers the
complete registered source and its five backend gate families. Actual
foundation registration and public-interface integration remain open; the
preserved stock compiler uses a different layout and blinding path.
This theorem does not cover the existing
recursive chain, the 37 KB measurement, a direct full-size ZisK instance,
quantum oracle queries, or concrete Keccak without the ROM idealization.

The [F7 checker](tools/check_foundation_theorem_f7.py) pins F2–F6 certificates,
checks exact budget arithmetic and decoder inequalities, and verifies all
221 source hashes. Its [certificate](results/plonky2-foundation-v1-theorem-certificate.json)
supports the proof; it is not formal verification. It performs no native
proof generation, extraction, protocol change, benchmark, or optimization.

Next: construct/authenticate an actual foundation registration and its
packet/common-failure boundary, using the proved source correspondence.
Concrete F7 closure requires an actual registration and a stated
quantitative PI assumption; the arithmetic checker does not establish them.
