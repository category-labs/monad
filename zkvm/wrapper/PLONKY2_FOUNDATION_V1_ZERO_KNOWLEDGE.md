# F6: joint packet zero knowledge

This note proves a concrete single-attempt privacy bound for the pinned
Foundation v1 prover in the classical programmable random-oracle model.
It includes wires, permutation accumulators, both masked quotients, the
entire FRI transcript, authentication data, grinding, and failure. It keeps
the architecture, masking rows, overlap, and parameters unchanged.

The statistical bound is not zero. At n=8192, its dominant algebraic term
is the witness-dependent denominator failure bound 37n/|K|, approximately
2^{-109.79}. The masking error is below 2^{-139} throughout t<=15. This
does **not** certify 128-bit statistical privacy. Oracle-query terms and
the remaining foundation obligations must also be accounted for.

## 1. Experiment, honest inputs, and source assumptions

Use F=Goldilocks, q=|F|, K/F quadratic, Q=q², trace H=<g> of size n, and
the disjoint query coset D from Foundation v1. Write t for the registered
number of initial queries, h=t+2, and m=2t+4=2h. Require t<=15 and 8h<=n.
Use the existing strict FRI degree d_0>=n+10. The registration uses affine
batching and derived fixed columns and is trusted and well formed.

In addition to F3's gate/index conditions, the honest masking interface is:

* There are 32 isolated Noop rows, each with 135 independent uniform F
  values. Its routed cells have identity sigma labels.
* There are 240 disjoint adjacent Noop row pairs. Each of 37 routed
  columns has one uniform shared value and exactly one two-cycle between
  its two cells. These classes have no other copy edges. No later builder
  operation connects to these rows.
* The caller supplies only the original circuit inputs. It does not
  preassign the prover's fresh masking targets. Witness generation yields
  a satisfying nonmask trace. Its other randomness can be fixed arbitrarily
  in the analysis and then averaged.

`Prover::build`, `add_terminal_zk_mask_rows`, `RandomValueGenerator`, and
the permutation forest implement this interface for the ordinary builder
use. The pairs call `connect`, not just a copy generator. Their unrouted
cells need no randomness; unspecified cells become zero in `full_witness`.
The private `from_masked_data` path is not a public unmasked constructor.
The API does not protect against arbitrary custom generators, fabricated
future-wire edges, or callers preassigning its private mask targets. Those
are outside this honest-input interface, and actual application provenance
still must be checked in F8–F9.

Model the external tagged Keccak interface by one random oracle with
256-bit outputs and 200-bit Merkle labels. The simulator may program fresh
inputs and sees the oracle table. Model private entropy as independent
uniform coins. The source uses `OsRng`, uniform `gen_range(0..q)` for F
sampling, and rejection sampling for salts. No extra PRG is assumed here.

An observer makes at most Q_pre oracle queries, chooses a public statement
and a permitted satisfying witness from that prior view, and receives one
completed encoded packet or a common failure symbol. It then makes at most
Q_post further queries. It sees no private prover traffic, intermediate
messages, timing, or diagnostics. The nonce is sampled privately after the
prior queries. The simulator receives the registration and statement, not
the witness. This is the atomic packet/failure interface already selected
in Foundation v1. The raw Rust `Result` has detailed errors; exposing them
or private intermediate state is not the interface asserted here.

The [application boundary and its pathwise proof](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md)
implement this interface for a permitted native prover invocation. Deployment
must retain the observation and single-attempt restrictions just stated.

The comparison is over the observer's coins, the oracle, and private
prover/simulator coins, including full raw oracle answers visible later.
The theorem is single-attempt. It is not an adaptive interactive prover
simulation or a quantum-oracle statement.

## 2. Evaluation spaces and the row coefficient lemma

For a finite set S of off-H points in K, let M_S be the product of their
distinct minimal-polynomial factors over F. Define the evaluation algebra
A_S=F[X]/(M_S). Repeated or conjugate points share coordinates.
Let dim_F A_S=d_S. Evaluations of a uniform F-polynomial of degree below n
are uniform in A_S whenever d_S<=n, by polynomial interpolation/CRT.

At most t initial points and zeta impose at most h F conditions on each
wire, partial product, and quotient chunk. A grand-product coordinate also
needs g*zeta and the shifted initial points, imposing at most m conditions.
These latent shifted values are necessary to compute quotient values.
All points are off H, since zeta is outside H union D and gD=D.

For h_0 in H, the row Lagrange polynomial is

\[
 L_{h_0}(X)=\frac{h_0(X^n-1)}{n(X-h_0)}.
\]

A nonzero F-linear functional on A_S assigns to this row a coefficient
lambda(h_0). Expand its quadratic coordinates using the trace pairing,
and collect distinct poles z and z^q. The result is h_0 times a rational
function with at most d_S poles and numerator degree at most d_S-1.
Its numerator is not zero: a nonzero functional has a nonzero residue at
some pole, and z^n-1 is nonzero off H. The denominator is nonzero on H.
Thus lambda vanishes at at most d_S-1 trace rows. Multiplication of the
row argument by g preserves this bound. This includes zero, base-field,
repeated, and conjugate evaluation points; no generic-position premise is used.

## 3. Conditional joint wire and accumulator law

Fix beta,gamma and a satisfying nonmask trace. If a nonmask denominator
vanishes, the prover fails. Otherwise condition the remaining masks on
all denominators being nonzero. This condition is a product of restrictions
on individual mask variables. An ordinary routed value excludes at most
one F value; a paired value excludes at most two. Masks remain independent
and uniform on their allowed sets. This is local conditioning at fixed
challenges, not a global change to the challenge distribution.

On success, copy consistency makes numerator factors a permutation of
denominator factors, so all numerators are also nonzero. Ordinary rows
have unit ratios. Each paired row has reciprocal ratios in its second
row, so a complete pair restores its incoming grand product C. In
particular, C is nonzero and independent of that pair's random values;
the accumulated incoming values are independent of all ordinary masks.

### Wires first

Fix every paired mask. For a nontrivial additive character of a wire's
consistent evaluation vector, the row coefficient lemma gives at least
32-(h-1)=33-h ordinary masks with nonzero coefficients. A uniform F value
with at most two exclusions has nontrivial Fourier coefficient at most
2/(q-2). Independence and Parseval/Cauchy–Schwarz therefore bound distance
from uniform by one half q^{h/2}(2/(q-2))^{33-h} per wire. Jointly over
135 columns the bound is

\[
 \epsilon_W=\frac{135}{2}q^{h/2}
                   \left(\frac2{q-2}\right)^{33-h}.     \tag{1}
\]

This replaces the wire evaluations by independent uniform consistent
vectors **jointly with the paired masks and all accumulator evaluations**.
The latter do not depend on ordinary masks. Independence across wire
columns also survives the product success conditioning.

### Pair chunk multipliers

For a paired first row x and routed column j, the first ratio is
(u-a)/(u-b), where a=-beta*k_j*x-gamma and b=-beta*k_j*g*x-gamma.
If beta=0, every accumulator is exactly one on success; its second
coordinate is zero. The simulator treats this branch exactly.

If beta is nonzero and beta,gamma are both in F, the ratio maps
F minus {a,b} bijectively to F^* minus {1}. A nontrivial multiplicative
Fourier coefficient has magnitude 1/(q-2). This is the scalar branch.

Otherwise, discard pairs where any routed column has a or b in F, or
a=b^q. If beta is not in F, each base-field-root equation excludes at most
one x per column; if beta is in F and gamma is not, neither root is base
field. The conjugacy equation has a nonzero linear coefficient: beta=g*beta^q
would imply beta=g²*beta, contradicting beta!=0 and g²!=1. Hence at most
3*37=111 pairs are discarded. Condition on arbitrary allowed masks there.

For a retained wire, the minimal polynomials of a,b are distinct irreducible
quadratics. A nontrivial character chi of K^* induces the character
f -> chi(f(a)/f(b)) modulo their product. Both local characters are
nontrivial, so it is primitive; it is trivial on constants, so it is even.
The standard finite-field Dirichlet L-function formula gives one trivial
factor (1-T) and two reciprocal roots of modulus sqrt(q). See
[Perret-Gentil, Section 4.1, equation (20)](https://c.pgdm.ch/publications/roots-L-functions-characters.pdf#page=20).
Its coefficient of T is the sum over monic linear polynomials, giving
|sum_{u in F} chi((u-a)/(u-b))| <= 1+2sqrt(q).

Each chunk has at least seven independent factors. Use the conservative
coefficient bound (1+2sqrt(q))/(q-2)<=3/sqrt(q), also covering the scalar
branch. The statistical distance of a chunk from uniform on K^*, or F^*
in the scalar branch, is at most one half q(3/sqrt(q))^7. There are at
most 240*5=1200 chunks. Replacing the retained independent chunks costs

\[
 \epsilon_C=600\,q(3/\sqrt q)^7.                       \tag{2}
\]

### Accumulator evaluations

Write R_1,...,R_5 for the uniform chunk multipliers in one retained pair.
Its randomized accumulator rows are

\[
 Z(gx)=C\prod_{j=1}^5R_j,\quad
 P_r(x)=C\prod_{j=1}^rR_j,\quad
 P_r(gx)=C\prod_{j=r+1}^5R_j\quad(1\le r\le4).
\]

The other Z value is C. These nine nonconstant monomials are distinct.
For any nonzero functional of the joint accumulator evaluations, choose
one active polynomial coordinate. Its row coefficient is nonzero on at
least

\[
 k=240-111-(m-1)=130-m                                \tag{3}
\]

retained pairs. For two F-coordinate polynomials, the dual trace pairing
combines their row coefficients into one K coefficient; it is nonzero if
either coordinate coefficient is nonzero. Multiplication by C preserves
that property. Distinct monomials prevent cancellation with other active
accumulator components on that pair.

For a contributing pair, choose a multiplier variable in a nonzero
monomial. Its coefficient is a nonzero multilinear polynomial of degree
at most four in the other variables. Over K^* it vanishes with probability
at most 4/(Q-1). Otherwise the nontrivial additive-character average in
the chosen variable has magnitude 1/(Q-1). Thus the pair coefficient is
at most 5/(Q-1). Independent pairs multiply these bounds. The same proof
over F^* gives 5/(q-1); we keep the conservative 10/(q-1) from the draft.

There are at most 10m base coordinates in the quadratic branch and 5m
in the scalar branch. Fourier inversion therefore gives conservative bounds

\[
 \epsilon_{A,K}=\tfrac12 q^{5m}(5/(Q-1))^k,\qquad
 \epsilon_{A,F}=\tfrac12 q^{5m/2}(10/(q-1))^k.           \tag{4}
\]

After the wire replacement, accumulator replacement is valid jointly
with those independent wires. The result is the uniform consistent law
for each active F-coordinate polynomial, with zero companion coordinates
in the scalar branch and constant accumulators in the beta=0 branch.
For every fixed admissible set of points and challenges on a possible
success branch, the total evaluation error is bounded by

\[
 \epsilon_{eval}=\epsilon_W+\epsilon_C+
                 \epsilon_{A,K}+\epsilon_{A,F}<2^{-139}
                 \quad(1\le t\le15).                  \tag{5}
\]

The sum in (5) is conservative; only one accumulator branch is used.
The estimate is uniform in the nonmask trace, discarded paired masks,
and evaluation points. At t=15 the active-pair count is still 96.

## 4. Quotients and the entire FRI transcript

Let S_Q contain zeta and the distinct initial points. Its evaluation
algebra has dimension at most h. For each quotient the code independently
draws eight polynomials B_j in F[X] of degree below h. There is a fresh
draw for each boundary and for each quotient. With offsets
o=(0,n-h,...,7(n-h),7n), the mask adds X^{o_{j+1}-o_j}B_j to chunk j
and subtracts B_j from chunk j+1. The maximum shifted degree is below n
because 8h<=n. The reconstruction polynomial is unchanged.

In A_{S_Q}, each B_j is uniform and independent by interpolation. The
boundary map from eight values to nine chunk values is injective: its last
coordinate is -B_7, and backward substitution recovers all remaining B_j.
Its image is in the reconstruction kernel. Reconstruction is surjective
since the coefficient of chunk zero is one, so the kernel has exactly
|A_{S_Q}|^8 elements. The mask map therefore parametrizes the whole kernel.
Conditional on the unmasked data, chunk evaluations are uniform among
vectors reconstructing the two quotient values. This law depends only on
the local wire, accumulator, shifted-Z, and fixed evaluations, not on the
other coefficients of the original polynomials.

The simulator computes those quotient values from the same scalar constraint
expressions as `eval_constraints`, divided by X^n-1 at the selected points.
Both formal extension coordinates are retained as in F3. It uses the
quotient value in chunk zero and zero in the other chunks, then applies
the independent boundary masks. This is a pointwise sampler; its temporary
quotient values need not extend to an honest low-degree quotient polynomial.
The kernel argument includes zeta=0, base-field points, and repetitions.

Marginalizing the real boundary masks first gives this same conditional
kernel law. Applying it to the replacement evaluations of Section 3 is
then a data-processing step, adding no statistical error. We do not claim
wire uniformity after conditioning on arbitrary real quotient disclosures.

For the FRI step, write P for the nine-level affine combination of the raw
and divided-difference polynomials, excluding R. Honest degree accounting
from F1 gives deg P<=n+8. The source draws two independent F-polynomials
of strict degree d_0 for R in K[X]_{<d_0} and computes

\[
 U=R+(u+\nu X)P.                                      \tag{6}
\]

The translate has degree below d_0. Once the initial salted commitments
are deferred as below, R is independent of the other polynomials and
the challenges. Translation in K[X]_{<d_0} makes U uniform and independent
of all those data, including the boundary masks. The simulator samples U
directly, then computes every FRI tree, fold, final coefficient, and FRI
opening using the actual affine rules. It supplies an initial mask value
as R(x)=U(x)-(u+nu*x)P(x), computing P(x) from the sampled local values and
earlier opening claims. Coupled local evaluations give exactly coupled R
coordinates and FRI disclosures. The extra FRI fiber positions reveal
only U; they require no additional wire or accumulator conditions.

## 5. Simulator in transcript order

The following algorithm receives only the registration and statement.
It maintains the external RO table and uses the native encodings/samplers.

1. Draw a uniform 256-bit nonce. If any prior canonical per-proof query
   uses that nonce and registration namespace, return failure.
2. For the wire tree, draw independent uniform 200-bit labels for its N
   leaves, then compute its internal nodes normally. Append its root and
   sample beta,gamma by the actual bounded samplers. Abort on exhaustion.
3. Sample independent uniform degree-below-n F-polynomials for the 135
   synthetic wires and active accumulator coordinates. Use constant one/zero
   accumulators for beta=0, or zero companions in the scalar branch. These
   polynomials supply consistent early and later evaluations. Create the
   accumulator tree from independent leaf labels, append its root, and
   draw the two quotient challenges.
4. Draw independent degree-below-h boundary polynomials for the two
   quotients. Create the quotient/mask tree from independent leaf labels
   and append its root. Draw zeta using the native exclusion sampler.
5. Evaluate the synthetic polynomials at zeta and g*zeta. Compute quotient
   values and chunk values by Section 4. Supply the registered fixed
   openings, append the complete opening vector, and sample batch challenges.
6. Sample U uniformly in K[X]_{<d_0}. Run the actual FRI commitment/fold
   procedure, append the final coefficients, and run the native search for
   the first valid work index. Return failure on challenge or work exhaustion.
7. Obtain the t native query indices. At each distinct initial position,
   evaluate the same synthetic polynomials, boundary masks, and latent
   shifted Z values. Compute chunk and R values as in Section 4. For each
   opened private leaf sample one independent salt in F^4, retaining it
   for repeated openings.
8. Program that complete canonical leaf input to its previously chosen
   200-bit label followed by an independent uniform 56-bit suffix. On a
   conflicting preexisting entry, return failure. Supply its authentication
   path and the honest U-based FRI paths, then apply the public codec.

Step 8's inputs are distinct by context and position. With a fresh namespace
they cannot already have been queried during steps 2–7: initial internal
nodes, FRI leaves, and challenge/work/query inputs have different roles or
tree IDs. The only prior conflicts are covered by step 1's nonce event.
All scalar quotient equations, affine batch equations, FRI equations, and
authentication checks hold by construction. No satisfying private witness
or private child proof is needed by the simulator.

The algorithm's expected work includes native polynomial/tree operations,
uniform sampling of the synthetic polynomials, and about 2^w work trials;
the search is capped at 128*2^w. This is an explicit simulator cost relative
to the registered honest work budget, not an assertion that grinding is free.
No implementation of this simulator or large proof run is supplied by this
mathematical closure.

## 6. Oracle deferral, adaptivity, and programming

Let Bad_nonce mean that the private fresh nonce was already named by a
prior canonical query. Each such query names one nonce in its applicable
per-proof context, so Pr[Bad_nonce]<=Q_pre/2^{256}. Work with the remaining
namespace, without conditioning any later challenge on acceptance.

Temporarily defer the real prover's three salted initial leaf evaluations.
Assign independent 200-bit labels, compute internal nodes normally, and
retain the real leaf payloads and independent salts privately. Real leaf
inputs are distinct by position and type. Thus their labels have exactly
this uniform law on fresh inputs. Install only those leaf entries opened
in the packet, with independent 56-bit suffixes. The full real and deferred
oracle experiments differ only if a later observer query hits an omitted
private leaf input.

In the experiment with omitted entries, every unopened leaf salt remains
uniform in F^4 and independent of the entire visible view. A query names
one position and proposes one salt. Couple through the first exact omitted
input hit; union over adaptive queries costs at most Q_post/q^4. There is
no factor 3N: a query guesses the salt of its named position, not the salt
of any interchangeable leaf. Formally, continue the omitted-entry game
without stopping; its observer choices do not depend on any unused ghost
salt, so each proposed hit has unconditional probability at most 1/q^4.

In this deferred experiment, initial labels and salts are independent of
the trace, boundary masks, and R. Each private challenge input is fresh
because of the nonce, type, literal prefix, ordinal, and counters. One can
generate its raw answer from an independent pre-sampled tape and install
that answer at the address when used. The same applies to internal-node
calls, unsalted FRI leaves, work trials, and query roles. No observer queries
interleave the private attempt. F5's framing and rejection laws justify
this exact lazy-sampling representation.
Only the first use of an address consumes a fresh tape value. Repeated
authentication or codec-verification calls reuse the installed table entry.

The resulting field challenges and query positions are functions of fresh
tapes, not of the trace masks. After the translation (6), U is independent
of these tapes and of the nonmask data. This allows the evaluation points
to be fixed for Section 3, including both early zeta openings and the later
initial queries. Future unused tape values may be imagined even on an
aborting execution; they need not be installed or exposed.

Use the same initial labels, U, tapes, and opened salts in the real/deferred
and simulated executions. Apply the joint evaluation replacement once,
followed by the quotient kernel law and the deterministic R/FRI mapping.
Except for its total variation error, early and late disclosures coincide.
Whenever they coincide, all batching, FRI, work, query, and codec addresses
also coincide. Their raw responses—including unused output bits subsequently
queried by the observer—coincide. This is a joint coupling; it does not
condition the real trace on a commitment digest or apply a fixed-point
lemma after selecting witness-dependent points.

No digest-collision term is needed for this ZK coupling. Independent output
labels may collide in both games. Distinct canonical inputs remain distinct
because roles and positions are encoded; programming assigns a full fresh
response at each opened input. F5's separate collision/late-preimage term
belongs to knowledge soundness, not to this hybrid.

## 7. Failure events and the theorem

For any fixed satisfying masked trace and beta, each of the 37n denominator
factors forbids one gamma in K. The bounded permutation samplers have a
uniform product law on nonabort, with total mass at most one. In the deferred
experiment their coins are independent of the masked trace. Consequently

\[
 \Pr[\text{denominator failure}]\le 37n/Q.              \tag{7}
\]

The simulator omits this witness-dependent failure. Compare the real mask
law conditional on success **separately at each fixed challenge pair**,
where Sections 3–4 apply. Averaging over the original challenge law costs
at most (7) plus (5). Pairs making nonmask success impossible are entirely
charged to (7). There is no global reweighting of challenges by success.

All other cryptographic failure branches are treated as follows:

| Branch | Treatment |
| --- | --- |
| Bounded field-coordinate exhaustion, including DEEP candidates | Same native raw tapes, stopping rule, and failure output in both games |
| All eight completed DEEP candidates lie in H union D | Same native exclusion sampler and abort in both games |
| Work search exhausts its cap | Same trial tape and first-success rule; failure probability (1-2^{-w})^{128*2^w}<=e^{-128} when this stage is reached fresh |
| Accumulator does not close, or quotient degree assertion fails | Impossible for a satisfying trace with the stated mask/copy/gate conditions and nonzero denominators |
| Invalid witness generation or unsupported registration | Excluded by the honest-input/registration interface; not silently classified as a rare cryptographic event |
| Simulator programming conflict | Covered by Bad_nonce for opened inputs; omitted-leaf detection is charged separately |

The honest quotient constraints have degree at most 9(n-1), vanish on H,
and therefore yield quotients of degree at most 8n-9. The native 8n-point
coset interpolation recovers them without aliasing. The public build path
requires rate_bits>=3 and a valid field FFT domain. Masks preserve quotient
reconstruction and degree, and F1 supplies the honest FRI degrees. Thus no
additional witness-dependent degree failure is hidden in the table.

Native OS failures, memory faults, resource termination, timing, and exposed
diagnostics are outside the specified cryptographic packet/failure experiment.
The claim does not assert that an existing application already suppresses
those observations. This is a deployment/interface obligation for F8–F9.

For every observer with the stated pre/post budgets, the distinguishing
advantage between one real attempt and this simulator is at most

\[
 \epsilon_{F6}\le\frac{37n}{Q}+\epsilon_{eval}
             +\frac{Q_{pre}}{2^{256}}+\frac{Q_{post}}{q^4}. \tag{8}
\]

Clip the bound at one. Field/DEEP/work failures are reproduced, so their
common probabilities are not added to (8). For reference, if
rho=(2^64-q)/2^64 and eta=(n+N)/Q, a conservative non-denominator abort cap
for one fresh attempt is (80+6*sum b_i)*rho^8+eta^8+e^{-128}; it is a
completeness quantity, not a second ZK penalty. In a sequence of attempts,
one-at-a-time hybrids add the single-attempt errors and a nonce-reuse bound;
this note does not approve a concrete multi-attempt budget.

## 8. Source evidence, checks, and remaining scope

The source is the unchanged 221-file manifest used by F1–F5. The relevant
paths under the backend are:

| Property | Source |
| --- | --- |
| Mask rows, isolated pair construction | `plonky2/src/plonk/circuit_builder.rs`: `add_terminal_zk_mask_rows`, `blind_and_pad` |
| Fresh uniform mask values and zero defaults | `plonky2/src/iop/generator.rs`, `iop/witness.rs`; `field/src/types.rs`, `goldilocks_field.rs` |
| Permutation chunks, coordinate identities, failure | `plonky2/src/terminal_zk/algebra.rs`: `accumulators`, `Permutation::constraints` |
| Independent boundary draws and kernel map | `algebra.rs`: `masked_quotient_chunks_with_overlap`, `quotient_chunks_with_masks` |
| Independent full-degree two-coordinate R | `terminal_zk/mod.rs`: `Prover::prove` |
| Coefficient-one R and degree-preserving translation | `terminal_zk/affine.rs`: `batch_polynomial`, `batch_value` |
| Four F salts, nonce, tagged RO and search | `terminal_zk/hash.rs`, `mod.rs` |
| All FRI disclosures and canonical packet | `terminal_zk/fri.rs`, `codec.rs` |

The [checker](tools/check_foundation_zero_knowledge_f6.py) verifies conservative
exact rational upper bounds for every t from 1 to 15, the evaluation-space
dimensions, pair counts, and a finite quotient-kernel example including zero
and a quadratic point. It checks every pinned source hash. Its
[certificate](results/plonky2-foundation-v1-zero-knowledge-certificate.json)
supports this mathematical proof and is not formal verification of it.

For the saved t=13,n=8192 example, h=15, m=30, and k=100. For the supported
endpoint t=15, h=17, m=34, and k=96. No mask budget or query parameter was
changed to obtain these conclusions. The public-coin degree slack used for
soundness does not enlarge honest evaluation spaces or alter this privacy law.

F6 is closed for the stated atomic programmable-ROM experiment and honest
input interface. F7 still must assemble completeness, knowledge soundness,
ZK, resource caps, and a concrete security target. F8 must finish full
implementation/interface correspondence, and F9 must bind the actual ZisK
application. This is neither a concrete-Keccak theorem nor a recursive ZK
theorem. Next: assemble F7 with these explicit errors before any optimization.
