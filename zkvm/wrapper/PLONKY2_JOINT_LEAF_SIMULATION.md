# Joint leaf simulation and a small masking repair

2026-12-08. The frozen 37 KB baseline remains unchanged. This note proposes a
new leaf protocol and estimates its size. It does not report an implementation
or a new proof.

**Source correction, 2026-12-08:** the frozen paired rows have witness copy
generators but no permutation copy constraints. The claim that their ratios
mix is withdrawn. The fixed-point mixing argument applies only after adding
explicit `connect` edges between the paired cells. This is an additional
required repair with no row or byte increase; it changes the sigma commitment.
See the [source and geometry check](PLONKY2_TERMINAL_GEOMETRY.md).
Canonical quotient chunks and the unmasked FRI batch also lack a joint
simulation argument for the frozen proof. No registered witness-recovery
experiment or packet distinguisher was run.

The smallest repair found that preserves the present FRI degree and domain is:

1. Add explicit permutation constraints to the paired masking cells.
2. Replace two base-field permutation challenge pairs by one quadratic-extension
   pair, represented in the same 20 base-field accumulator columns.
3. Replace eight canonical quotient chunks by nine overlapping, independently
   masked chunks for each of the two quotients.
4. Put a uniform quadratic-extension FRI mask under the existing quotient cap,
   and use it with a distinct batching exponent.

This adds **928 bytes to the leaf proof ceiling**. It need not increase the
terminal proof ceiling if recursion returns to the frozen geometry. The
conditional terminal bound is **37,359 bytes**, or **39,433 bytes** if its rows
double while its other proof dimensions stay fixed. Neither is a measured
result for the repaired protocol.

## What the current masking establishes

Write \(F=\mathbb F_q\), where \(q=2^{64}-2^{32}+1\), and let \(K/F\) be
quadratic. The trace subgroup \(H\) has \(n=2^{19}\) points; its generator is
\(g\). The disjoint LDE coset \(D\) has \(8n\) points.

Fix a valid source trace outside the masking rows. The direct-opening
experiment samples the specified permutation challenges and row masks
independently. Its evaluation points may depend on those challenges but not
on the masks or their commitments. Every point is outside \(H\). Failure from
a zero permutation denominator is an explicit output.

| Component | Result for the frozen leaf |
| --- | --- |
| Wire evaluations | Ordinary random rows statistically hide the joint evaluations, including conditioning on allowed nonzero permutation factors. |
| Grand products and partial products | Frozen mask rows have identity sigmas and unit ratios. The below-\(2^{-165}\) mixing bound requires adding the missing permutation constraints; it does not describe the frozen code. |
| Denominator failure | The current two base-field repetitions give the coarse upper bound \(160n/q<2^{-37.6}\). This is an upper bound on a simulation loss, not a measured attack advantage. |
| Canonical quotient chunks | Their reconstruction is bijective at the polynomial level. There is no nonzero additive mask that preserves all eight degree bounds and the quotient. Existing row masks might still hide their joint openings; that has not been proved. |
| Unmasked FRI batch | A universal full-rank claim for every challenge is false under a conditional same-statement witness premise. The exceptional event is extremely small; useful generic-rank bounds and concrete leakage remain unresolved. |

The [permutation analysis](PLONKY2_JOINT_PERMUTATION.md) proves the fixed-point
estimate using character bounds and independent masking pairs. It handles
coincident or zero challenges as public branches instead of discarding them.
The wire estimate uses a product across columns; counting only total random
scalars would not establish the result.

For joint quotient simulation, the points include latent values that are not
transmitted. At a FRI position \(x\), computing the quotient numerator needs
\(Z(gx)\) as well as \(Z(x)\). There are at most 60 base-field conditions per
grand-product coordinate, and at most 30 per wire or partial-product column.
The proof uses these bounds, not just the two DEEP openings.

## Proposed protocol

Keep the frozen trace, ordinary mask rows, and paired row count. Add an explicit
`connect` between the paired cells in every routed column; copied witness
values alone are insufficient. The following changes concern the leaf only.
Ordinary recursion retains its existing protocol but must verify this new leaf
relation. The [terminal-only alternative](PLONKY2_FULL_TRANSCRIPT_ZK.md) avoids
the separate recursive privacy obstacle.

### Permutation challenges

After the wire commitment, sample one \((\beta,\gamma)\in K^2\). Compute one
grand product and nine partial products over \(K\), storing each in two
\(F\)-coordinate polynomials. This preserves 20 committed scalar columns.
Both grand-product coordinates open at \(g\zeta\), just as two scalar grand
products do in the frozen format.

Enforce both coordinate identities separately. At \(\zeta\in K\), the two
coordinate polynomials each have an evaluation in \(K\). A single value of the
combined \(K\)-coefficient polynomial loses information and must not replace
that pair. Equivalently, the verifier's coordinate arithmetic lives in
\(K\otimes_F K\), with the coefficient and evaluation roles distinguished.

Retain two independent base-field PLONK quotient-combination challenges.
Eight-factor permutation chunks still give numerators of degree at most
\(9(n-1)\), hence quotients of degree at most \(8n-9\). Field-coordinate
multiplication is bilinear and does not raise this degree.

The same paired-row argument applies to the extension variant. Its
denominator-failure upper bound becomes \(80n/q^2<2^{-102.6}\). This replaces
the weak base-field failure accounting without adding proof columns. It
changes arithmetic, transcript interpretation, and the verifier registration.

### Quotient chunks

For each quotient \(T\in F[X]_{<8n}\), set \(h=30\), \(s=n-h\), and
\[
(a_0,\ldots,a_8)=(0,s,2s,\ldots,7s,7n).
\]
Choose any deterministic decomposition
\(T=\sum_{j=0}^{8}X^{a_j}U_j\), with \(\deg U_j<n\).
For each adjacent boundary independently draw \(S_j\gets F[X]_{<h}\) and set
\[
U_j\gets U_j+X^{a_{j+1}-a_j}S_j,\qquad
U_{j+1}\gets U_{j+1}-S_j.
\]
Use separate draws for all eight boundaries and both quotients. Each update
cancels in the reconstructed quotient. All chunks remain below degree \(n\).
Any chunks satisfying those degree bounds reconstruct a polynomial below
degree \(8n\), including maliciously chosen chunks.

At \(\zeta\) and 28 base query positions, the evaluation algebra has dimension
at most 30 over \(F\). The boundary masks are uniform in this algebra. Their
image is exactly the kernel of the nine-to-one reconstruction map. Thus the
chunk evaluations are uniform subject only to the reconstructed quotient
values. Those values are computable from the simulated local gate and
permutation evaluations.

Nine chunks are minimal for this generic linear-reconstruction repair at
unchanged degree: eight degree-less-than-\(n\) chunks have exactly the
dimension of \(F[X]_{<8n}\), leaving no kernel. This does not prove global
optimality for the specific circuit or every possible protocol redesign.

### FRI batch mask

Draw \(R\gets K[X]_{<n}\) independently of all witness and chunk masks.
Commit its two base-field coordinates in the existing salted quotient tree.
This commitment precedes the DEEP and FRI batching challenges. Exclude these
two mask coordinates from the ordinary DEEP opening list.

Let \(P\) be the old DEEP batching rule applied to the repaired polynomial and
opening lists, excluding \(R\). For its batching challenge \(\alpha\in K\), run
the same FRI geometry on
\[
U(X)=R(X)+\alpha P(X).
\]
At each initial query, read both authenticated coordinates of \(R(x)\) and
check the modified batch value. No opening of \(R\) at \(\zeta\) is needed.
Multiplying the entire old batch by \(\alpha\) gives \(R\) a distinct exponent.
Adding \(R\) to an existing power-zero term would allow those terms to cancel
without a batching challenge.

Conditioned on the other polynomials and challenges through \(\alpha\), but
not on \(R\) or its commitment, \(U\) is uniform in \(K[X]_{<n}\) independently
of the witness. A simulator samples \(U\), produces its FRI folds and final
coefficients, and answers mask queries with \(R(x)=U(x)-\alpha P(x)\).
The initial values used in \(P(x)\) come from the direct-opening and quotient
simulators. This gives their correct joint law with the FRI disclosures.

## Conditional joint simulation result

Consider the honest-verifier evaluation-oracle experiment. All challenges and
the at-most-28 initial positions are chosen from public coins independently of
prover randomness and previous prover messages. The permutation challenges
\(\beta,\gamma\) and DEEP point \(\zeta\) are independent uniform elements of
\(K\). Positions follow a fixed public distribution on \(D\); the FRI batching
and folding challenges are fresh uniform elements of \(K\).

The observer sees these challenges, designated initial evaluations and DEEP
openings, FRI evaluation blocks and final coefficients, or an explicit failure.
It sees no commitment digests, salts, authentication paths, or grinding
transcript and makes no additional or adaptive oracle queries. The simulator
produces this complete restricted view. Its distribution is independent of the
private witness up to
\[
\epsilon_{\rm eval}
 \le \frac{80n+9n}{q^2}+2^{-165}
 <2^{-102.5}.
\]
The first term accounts for extension-field permutation denominators and a
uniform DEEP point in \(H\cup D\). The remaining term is the direct-opening
mixing loss. Quotient masking and the independent FRI mask add no statistical
loss in this experiment. The component notes give the algebra and conditioning.

This is a bound for one execution of the stated evaluation experiment. It is
not a concrete Fiat–Shamir, multi-proof, or recursive privacy bound. Repeated
attempts need their own accounting. The estimate is an upper bound, not a
measured distinguishing advantage.

The simulation cannot simply condition on a real Merkle cap: that cap depends
on the very randomness being replaced. A commitment/transcript proof must
simulate caps, opened salts, paths, challenge extraction, and grinding jointly.
The existing recursion gap also remains: programmed oracle responses must be
reconciled with the concrete Poseidon equations in the parent circuits.

For soundness, adding \(R\) gives one more committed oracle term. An exact
codeword cancellation argument follows from distinct powers of \(\alpha\).
A proximity and opening-binding theorem must still account for that term.
The new permutation challenges also need an updated soundness ledger.
The privacy estimate above does not establish a 100-bit security level for
the proof stack.

## Size impact and implementation decision

The [cost model](tools/plonky2_joint_mask_cost.py) reproduces all six frozen
stage ledgers before projecting changes. Its
[saved output](results/plonky2-joint-mask-cost.json) gives:

| Quantity | Frozen | Proposed, conditional on stated geometry |
| --- | ---: | ---: |
| Leaf raw proof | 190,272 B | 191,200 B |
| Leaf compact ceiling | 182,440 B | 183,368 B |
| Complete terminal ceiling, 4,096 rows | 37,359 B | 37,359 B |
| Complete terminal ceiling, 8,192 rows | — | 39,433 B |

The leaf increase is \(28\cdot4\cdot8+2\cdot16=928\) bytes: four extra queried
base values and two extra extension-valued openings. The quotient leaf expands
from 20 to 24 elements including salts. Both lengths occupy three rate-eight
Poseidon blocks. No new cap, authentication path, fold, or terminal coefficient
is added at the same leaf geometry.

There are 88,223 padding rows in the leaf. This is not a guarantee for the
recursive circuits: their costs depend on verifier arithmetic, selectors,
constants, and proof shape. The third standard layer has little spare space
before its next power-of-two boundary. Rebuild the chain's common circuit data
before asserting a final ceiling. The 36,759-byte measured packet itself
cannot be reused with this new protocol.

A 464-byte alternative enlarges the degree test instead of using a ninth
chunk. It changes the FRI rate and requires new degree/proximity accounting.
It is not a security-matched comparison at unchanged grinding. The 928-byte
candidate is the smallest repair found under the frozen FRI degree,
rate, domain, and query count.

The [algebra checker](tools/check_joint_leaf_masks.py) verifies overlap
reconstruction, the full boundary-mask evaluation rank, loss of rank when a
mask is reused, and the extension-mask support. Its
[saved results](results/plonky2-joint-mask-algebra.json) also reproduce the
numerical error and rate estimates. These checks validate finite-field
identities and accounting; they do not test a patched backend or replace the
general arguments.

An unmerged upstream [repair draft](https://github.com/0xPolygonZero/plonky2/pull/1625)
is useful design context, but its repeated boundary-mask draw and its
base-field FRI mask do not implement this argument. The
[component analysis](PLONKY2_JOINT_QUOTIENT_FRI.md) records the differences.
The [paper](https://eprint.iacr.org/2024/1037) explicitly distinguishes
on-domain randomization from its subgroup-mask folding example. We therefore
do not label the frozen scheme broken solely from that example.

**Recommended next step:** implement this candidate under a new profile and
first build/count the complete recursive chain without generating proofs.
Check both permutation coordinates, independent mask draws, quotient
reconstruction, and the distinct FRI mask exponent. Then derive the final
size ceiling from the new common data and run small correctness proofs.
Keep the sealed baseline untouched while completing the commitment,
Fiat–Shamir, and recursive-composition arguments.
