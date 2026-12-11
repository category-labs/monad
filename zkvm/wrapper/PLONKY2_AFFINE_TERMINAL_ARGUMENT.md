# Affine batching and FRI for the terminal protocol

Foundation v1 now gives the authoritative [finite batching and folding
reduction](PLONKY2_FOUNDATION_V1_AFFINE.md). It closes the public-coin F2
obligation, including exact degree conventions and conditioning. The broader
extraction, privacy, and ROM material below remains supporting draft material.
Historical counts such as 206 raw words and 208 openings describe c=6;
Foundation v1 uses c+200 raw words and c+202 openings for a registration with
c constant columns.

The affine terminal candidate changes the proximity test for the terminal proof. The public-coin argument below applies to arbitrary committed words and opening claims. It also identifies the changes needed to preserve packet privacy for a satisfying witness. The parameter screen evaluates the public-coin terms before adaptive query budgets and commitment binding. [Terminal knowledge argument](PLONKY2_TERMINAL_KNOWLEDGE.md)  /  [Parameter screen](tools/plonky2_terminal_affine_screen.py)

## Combiners and degree schedule

Let \(F\) be Goldilocks, let \(K/F\) be quadratic, and write \(q=|F|\) and \(Q=q^2\). The trace subgroup \(H\) has size \(n\) and generator \(g\). Let \(D_0\subset F^\times\) be the disjoint LDE coset of size \(v_0\). For fold \(i\), let \(r_i=2^{b_i}\), \(D_{i+1}=\{x^{r_i}:x\in D_i\}\), and \(v_{i+1}=v_i/r_i\). All degree bounds \(d_i\) below are strict. Choose \(d_0\ge n+10\) with each \(r_i\mid d_i\), and set \(d_{i+1}=d_i/r_i+b_i<v_{i+1}\).

On a domain with coordinate \(x\), an equal-degree level combines two words \(f,g\) by
\[
g(x)+(u+\nu x)(f(x)+\theta g(x)).
\]
Draw \((\theta,u,\nu)\) independently and uniformly from \(K^3\) for each level. At one level, every pair uses the same triple. A polynomial output of degree at most \(d\) is supposed to have inputs of degree at most \(d-1\). An asymmetric last level combines words \(R,P\) as \(R(x)+(u+\nu x)P(x)\) with a fresh uniform pair. Its two input degree limits are \(d\) and \(d-1\), respectively.

The verifier sees the raw commitments and DEEP claims before drawing the batch challenges. The DEEP point is uniform outside the trace subgroup and original LDE coset. Multiplication by the trace generator preserves the LDE coset, so both opening-point denominators are nonzero there. It forms 414 words from 206 raw words and 208 divided differences, with the registered ordering and fixed columns. A claim \((j,z,w)\) uses \((f_j(x)-w)/(x-z)\). Pad to 512 words with public zero words and apply nine equal-degree levels in the coordinate \(x\). The asymmetric level combines the result with the extension-valued word \(R\) committed in the quotient tree. Write \(U\) for the resulting word. For an honest trace every nonmask input polynomial has degree below \(n\), including the divided differences. The nine levels and the asymmetric level raise the upper bound by at most ten. A uniform honest \(R\in K[X]_{<d_0}\) therefore gives an honest \(U\in K[X]_{<d_0}\).

The prover commits the initial FRI word \(G_0\) before receiving the first fold challenges. The verifier compares \(G_0(x)\) with \(U(x)\) at each original query. In round \(i\), let \(c_j(y)\), \(0\le j<r_i\), be the coefficients of the unique interpolant of the committed word \(G_i\) on the fiber \(x^{r_i}=y\), using the monomial basis in \(x\). The verifier combines these \(r_i\) words using \(b_i\) equal-degree levels in the child coordinate \(y\). It compares the combination with \(G_{i+1}(y)\), or with the final polynomial when this is the last fold. For an honest \(G_i\), the fiber coefficient polynomials are its residue-class coefficient polynomials from \(\sum_j X^j C_j(X^{r_i})\). Each has degree below \(d_i/r_i\). The honest fold fits \(d_{i+1}\).

## Simultaneous agreement and finite errors

Use the finite version of the asymmetric theorem. On a domain of size \(v\), suppose a polynomial of degree at most \(d\) agrees with the output on at least \(A\) positions. Outside the theorem's exceptional set of challenges, the theorem decomposes this polynomial into the specified two input polynomials, preserving all but one of the agreements. For the equal-degree level, fix \(\theta\) and apply this result to \(g,f+\theta g\). Before \(\theta\) is drawn, list the pairs of degree-at-most-\(d\) polynomials sharing at least \(A-1\) agreements with \(f,g\). The degree-\(d\) coefficients of such a pair must cancel in \(f+\theta g\). Each pair with a nonzero high coefficient in \(g\) forbids at most one value of \(\theta\). Outside these values the recovered pair has both degrees below \(d\). This is the additional list-size term in the equal-degree bound. [Affine combiner bounds, Theorems 4.10 and 5.1](https://arxiv.org/html/2611.15128v2#S5)

For multiple pairs, pack the symbols into a coefficient extension of \(K\) using a \(K\)-basis. Evaluation and combination commute with packing. The entire tuple loses one common position per level. The finite count applies to this packing with challenges still in \(K\). The interpolation dimension, excluded-pair degree count, and nonpersistent hyperplane-section count have the same bounds over the coefficient extension. A nonzero affine condition on a pair of challenges has at most \(Q\) solutions in \(K^2\), even for coefficients in the larger field. The persistent-list intersection bound counts domain positions and is unchanged by coefficient packing. Thus the challenge count is the finite one from Theorem 4.10, divided by \(Q^2\), and the equal-degree list surcharge uses \(Q\). The packing proof of Theorem 5.2 gives these counts and the common agreement conclusion. [Simultaneous packing proof, Theorem 5.2](https://arxiv.org/html/2611.15128v2#S5)

For clarity, let \(L(v,A,e)=\lfloor v(A-e)/(A^2-ve)\rfloor\), used when \(A^2>ve\). A list of distinct polynomial tuples of degree at most \(e\) with at least \(A\) common agreements has size at most \(L(v,A,e)\). Select exactly \(A\) agreements per tuple. For list size \(l\), the sum of all squared point multiplicities is at most \(lA+l(l-1)e\). Cauchy-Schwarz bounds it below by \(l^2 A^2/v\), giving the formula.

For the finite affine bound let \(m,D_*\) be the interpolation parameters. Put \(M=\min(D_*,\lfloor(mA-D_*-1)/d\rfloor)\) and \(B=\lceil(A+\sqrt{vd})/2\rceil-1\). The count uses \(M\ge1\), \(B^2>v(d+1)\), and the interpolation inequality
\[
\sum_{j=0}^M (D_*-j+1)(mA-D_*-dj)
 > v\sum_{j=0}^{\min(M,m-1)} (D_*-j+1)(m-j).
\] Here \(Q\ge \binom v2\), so a valid upper bound for each equal-degree level is
\[
 \frac{L(v,B,d+1)+L(v,A-1,d)}{Q}
 +\frac{D_*^2+4d^2M^2D_*^3(v/(A-B))^2}{Q^2}.
\]
The asymmetric level can omit \(L(v,A-1,d)/Q\). The screen conservatively retains it. Choose the theorem's agreement margin by setting \(\sqrt{d/v}+\eta=A/v\). For the screened bounds this gives \(0<\eta<1-\sqrt{d/v}\).
An independent calculation for the two 15-query examples confirmed the interpolation conditions at every level. The batch and fold error exponents for \(n=4096\) are 116.329, 118.044 and 117.875. For \(n=8192\) they are 116.342, 118.070 and 117.988.

If a designated set is contained in a polynomial's agreement set, the recoverable input tuple retains that designated set with at most one point removed. Apply this statement backward with the surviving designated set at each level. It is maintained even if an output polynomial also agrees at other positions. Earlier forward levels fix the received words of each next level before its fresh coins. A union bound sums the per-level errors with no factor for the number of pairs within a level.

## Extraction from the initial batch

Fix the received words and claims before the batch coins. Let \(a\) be the target agreement fraction, \(A_0=\lceil a v_0\rceil-10\), and use \(a_0=a+10/v_0\) for the initial FRI weight threshold. Assume \(A_0>d_0\) and \(A_0^2>v_0(d_0-1)\). If \(G_0\) has agreement weight at least \(a_0\) with a polynomial of degree below \(d_0\), there are at least \(a_0v_0\) initial-link positions where the polynomial equals \(U\). Reverse the asymmetric level and then the nine equal-degree levels using that set. This leaves a common support of at least \(A_0\) positions, with each nonmask input representative of degree below \(d_0-10\). The mask has a representative of degree below \(d_0\) on this support and appears in no subsequent algebraic condition. A malicious mask may be any received word. This argument imposes no distribution or independence condition on it.

Write \(P_j\) for a raw word representative and \(B_k\) for the divided-difference representative for claim \((j,z,w)\). On the common support,
\[
 P_j(X)-w=(X-z)B_k(X).
\]
The equality holds as a polynomial identity by the degree and support bounds, so \(P_j(z)=w\). Every raw word has values in \(F\) on \(D_0\subset F\). Its representative and coefficientwise conjugate agree on the support and have degree below \(d_0\), so the representative lies in \(F[X]\). The same root count identifies any registered fixed-column representative with the public polynomial. The zero-padding representatives are zero.

The compatible raw tuple projects to each earlier commitment prefix. At each prefix list all tuples of degree at most \(d_0-1\) with at least \(A_0\) common agreements. Their count is at most \(\Lambda=L(v_0,A_0,d_0-1)\), and each list is fixed before the corresponding field challenges. The compatible tuple belongs to every relevant list. To obtain it from the frozen words, a Reed-Solomon list decoder can use the raw components packed over a coefficient extension and unpack each polynomial of degree below \(d_0\). The agreement threshold is above the Johnson threshold. Filter candidates by agreement and the DEEP claims, then read the selected wire polynomials on \(H\). The argument allows time polynomial in the oracle domain sizes, the tuple width and the field representation.

For the permutation pair, a candidate's zero denominator or equality of total identity and sigma products for an invalid copy assignment costs at most \(74n/Q\). For the quotient challenges, an unsatisfied row of a candidate gives a nonzero polynomial in the combination scalar of degree at most 134. The probability that both independent scalars miss the violation is at most \((134/q)^2\). These terms are each multiplied by \(\Lambda\). Permutation and gate numerators for the decoded columns have degree at most \(9(d_0-1)\). The chunk offsets remain tied to \(n\), with largest offset \(7n\). Multiplying a reconstructed quotient by \(X^n-1\) therefore has degree at most \(8n+d_0-1\le9d_0-1\). A nonzero residual passes its DEEP test with probability at most \((9d_0-1)/(Q-n-v_0)\) per candidate. The verifier checks the two residuals on the supplied evaluations using both coordinates of every extension accumulator. On a compatible tuple the quotient checks hold identically outside the DEEP exception. Outside the quotient and permutation exceptions, the decoded wire values satisfy all row and copy constraints. These are the arithmetic and opening implications of the terminal relation. [Algebraic prefix argument](PLONKY2_TERMINAL_KNOWLEDGE.md)

## Weighted FRI transitions and acceptance

Define the weight of \(y\in D_i\) to be the number of original positions mapping to \(y\) whose paths satisfy the initial link and all fold links into \(G_i\), divided by \(v_0\). Each point weighs at most \(1/v_i\). The agreement weight of a polynomial is the sum of these weights where it equals the committed word. At the last stage, use the transmitted polynomial as the received word for this definition.

Set \(a_{i+1}=a_i+b_i/v_{i+1}\). Given a child polynomial of sufficient agreement weight, designate its positive-weight agreement points. This set has size at least \(a_{i+1}v_{i+1}\). Each designated child point agrees with the expression computed from the parent fiber because a passing path reaches that point. Reverse the \(b_i\) levels on this set using threshold \(A=\lceil av_{i+1}\rceil\). The recovered polynomials \(C_j\) have degree below \(d_i/r_i\) and agree simultaneously with the true fiber coefficients outside at most \(b_i\) designated positions. The polynomial \(\sum_j X^j C_j(X^{r_i})\) has degree below \(d_i\). It agrees with the parent word on every fiber above the surviving positions. Paths that contributed to the surviving child weight also passed all parent checks. The parent polynomial therefore has agreement weight at least \(a_{i+1}-b_i/v_{i+1}=a_i\). This argument uses the preimage of the surviving support and does not assign uniform weight to a partially successful fiber.

On a transcript with no algebraic, batch or fold exception, either the extractor finds a satisfying assignment or the final polynomial has agreement weight below the final threshold \(a_s\). Exactly the paths counted by the final weight pass the pointwise checks. Hence \(t\) independent queries with replacement all pass with probability at most \(a_s^t\) on a fixed inadmissible prefix. If a separate work role requires \(w\) leading zero bits, the event for a fixed prefix and trial index also requires an independent work response and has probability at most \(2^{-w}a_s^t\). The earlier field exceptions retain their own coefficients. In a programmable-oracle extraction argument, freeze roots before each challenge group, count all activated groups and work trials, and add the positioned Merkle binding term. The affine levels in a group have distinct independent challenge roles and no intervening prover message. The result concerns extraction for the terminal relation with its concrete child verifier. Exact statement extraction includes the separate public-input binding term. [Adaptive accounting and commitment binding](PLONKY2_TERMINAL_KNOWLEDGE.md)

## Joint privacy with the larger degree bounds

Keep the honest wire, accumulator and quotient-chunk degree bounds below \(n\). At \(t\le15\), each wire, partial-product and chunk evaluation algebra has dimension at most \(t+2\). The two grand-product coordinates each use at most \(2t+4\) conditions, including shifted query locations. Choose independent overlap polynomials of degree below \(h\) with \(h\ge t+2\) and \(8h\le n\). The boundary map gives uniform samples on the quotient reconstruction fibers, including when the DEEP point is zero. The larger extracted degree bounds do not change this honest sampling law.

The ordinary masks replace the joint wire evaluations before the paired masks are replaced. At \(t=15\), every nonzero wire functional has nonzero coefficients on at least 16 of the 32 ordinary rows. The permutation argument has at least \(240-111-33=96\) contributing pairs for every nonzero functional. The logarithms to base two of the conservative wire, quadratic accumulator and scalar accumulator errors are below \(-457\), \(-1186\) and \(-386\), respectively. The chunk replacement remains below \(2^{-139.67}\). Together they give direct-evaluation error below \(2^{-139}\). Charge denominator failure by \(37n/q^2\) before conditioning on success. [Terminal transcript privacy](PLONKY2_FULL_TRANSCRIPT_ZK.md)  /  [Joint masking audit](PLONKY2_TERMINAL_PRIVACY_AUDIT.md)

Draw every coefficient of \(R\in K[X]_{<d_0}\) independently and uniformly. In the deferred private-leaf oracle experiment the initial labels are independent of all payloads. Conditional on the nonmask polynomials and batch coins, translation by \((u+\nu X)P(X)\) makes \(U\) uniform in the same degree space. The simulator derives the FRI blocks and final coefficients deterministically from this sampled \(U\) and the fresh fold coins. At an initial query it computes the affine batch from the simulated wire, accumulator and quotient evaluations, then supplies \(R(x)=U(x)-(u+\nu x)P(x)\). The verifier requests no DEEP opening of \(R\). The transcript coupling uses the same challenge blocks, salt draws, nonce and private leaf labels. It costs the same salt-guess and nonce-guess terms as the terminal transcript argument. The degree expansion introduces no new private polynomial evaluations at initial query positions.

The protocol must bind its new degree schedule, fold schedule, challenge ordering, overlap setting, transcript roles and codec under the registration. Use the prescribed domain sizes \(v_i\) for the FFT and Merkle trees, padding coefficient vectors to those sizes when required. The expanded bounds \(d_i\) generally are not powers of two, and the domain size stays fixed by the fold map. Encode exactly \(d_s\) final coefficients. When the codec omits fixed-column openings, derive them from the registered polynomials and retain their positions in the transcript and the batch. Atomic publication and a common public failure result preserve the experiment's observer interface. The external terminal backend implements these interfaces and passes reduced-parameter proof and replay checks. The derived fixed-column codec is also implemented; the affine inner recursive verifier remains a separate port. [Implementation evidence](PLONKY2_TERMINAL_IMPLEMENTATION.md).


## Derived fixed columns in the implemented variant

The derived-column registration binds the canonical coefficients of the public
fixed polynomials. The byte decoder computes their opening values before the
batch challenge group and their query values before reconstructing the first
FRI blocks. Object verification checks supplied fixed values against those same
polynomials. These values have the original positions in the equations and
transcript. Only their transmission and fixed-tree authentication are removed.

For privacy, the simulator has the registered public polynomials and computes
these values in the same way. The deferred-leaf experiment still involves the
same three private initial trees. Conditional on the public fixed polynomials,
the translation making the FRI batch uniform is unchanged. No fixed-column
value is programmed, and this codec change introduces no new privacy loss.

For extraction, use the registered fixed polynomials as the frozen fixed words.
The raw-prefix lists and designated supports remain those of the affine
argument. A fixed-word representative on more than its degree-bound number of
points must be the registered polynomial. The quotient equations therefore use
the intended selectors and sigmas. Fixed columns need no Merkle-awareness event;
the private and FRI authentication terms remain. If registration authentication
is computational rather than trusted setup input, add its failure probability.
This argument concerns the mathematical profile and the tested local verifier;
it does not establish an L1 key-installation mechanism or a recursive-chain bound.
[Derived codec and trust-boundary checks](PLONKY2_TERMINAL_IMPLEMENTATION.md).
