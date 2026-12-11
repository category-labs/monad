# Joint masking with explicitly constrained permutation pairs

**Source correction, 2026-12-08:** the frozen builder copies each paired value with `generate_copy` but does not call `connect`. The former installs a witness generator; only the latter adds the permutation constraint. The original version of this note incorrectly asserted that the frozen pairs formed two-cycles. They do not: their sigma labels are identity labels, so their ratios equal one on successful denominators. These masks contribute no accumulator randomness. The theorem below concerns a revised construction with explicit `connect` constraints, not the frozen proof. See [the terminal geometry/source check](PLONKY2_TERMINAL_GEOMETRY.md).

With those explicit constraints, the paired rows statistically hide the two grand products and 18 partial products at fixed off-trace points, jointly with the 135 wire polynomials, in the ideal experiment below. Witness-dependent division failure adds a statistical loss bounded by \(2^{-37.6}\) for two base-field challenges. The direct-opening argument does not cover canonical quotient chunks, FRI folds, or conditioning on commitment-derived points.

## Experiment and recurrence

Use the pinned source in [the leaf audit](PLONKY2_LEAF_ZK_AUDIT.md). Let \(F\) be Goldilocks with \(q=|F|=2^{64}-2^{32}+1\), let \(K/F\) be quadratic, and let \(H\subset F^\times\) have order \(n=2^{19}\) and generator \(g\). Fix a valid trace outside the masks. The prover samples the mask values independently and uniformly and draws two independent uniform challenge pairs \((\beta_c,\gamma_c)\in F^2\). The observer sees the challenges and direct evaluations, or a failure value if the prover encounters a zero denominator. The observer can fix evaluation points as functions of the challenges, independently of the masks. Every point is outside \(H\). For each polynomial the number \(m\) of scalar conditions is at most 60. This covers 28 initial FRI positions, their 28 shifts by \(g\) for computing quotient values, and two quadratic openings. Repetitions and conjugates share their conditions.

Retain the builder's 3,838 ordinary mask rows with one random generator per wire and no copy edges. The permutation forest merges only registered constraints, so each routed position on an ordinary row has its identity label as its sigma label. In the revised construction, explicitly connect the two cells in every routed column of each of the 3,840 pairs, and assign identical random wire values within each pair. Each connected pair then forms one two-cycle. A copy generator alone does not add this edge. Pinned source paths are circuit_builder.rs:514–533,928–975,999–1030, permutation_argument.rs:90–156, and generator.rs:316–337.

On a pair with first row \(x\), the two identity labels in routed column \(j\) are \(k_jx\) and \(k_jgx\). For its random wire value \(u\), write the first ratio \(r_{c,j}=(u+\beta_ck_jx+\gamma_c)/(u+\beta_ck_jgx+\gamma_c)\). The second ratio is its inverse. Split the 80 routed columns into ten chunks of eight and let \(R_{c,i}\) be the product of the ratios in chunk \(i\). For incoming grand product \(C_c\), the values at the paired rows are
\[
\begin{aligned}
Z_c(x)&=C_c,&
Z_c(gx)&=C_c\prod_{i=1}^{10}R_{c,i},&
Z_c(g^2x)&=C_c,\\
P_{c,r}(x)&=C_c\prod_{i=1}^{r}R_{c,i},&
P_{c,r}(gx)&=C_c\prod_{i=r+1}^{10}R_{c,i}
\quad(1\le r\le9).
\end{aligned}
\]
The second row gives a suffix product. Ordinary rows have unit ratios. On success every numerator is also nonzero because the copy permutation permutes the numerator factors into the denominator factors. Thus \(C_c\ne0\) and is fixed by the challenges and nonmask trace independently of the masks. Pinned source paths are prover.rs:392–448 and util/partial_products.rs:11–43,54–80.

## Direct joint distribution conditional on success

Fix the challenges. If a nonmask factor vanishes the prover fails. Otherwise, conditioning on success excludes at most two values per ordinary routed wire and at most four values per paired wire. This is a product event, so every mask remains independent and uniform on its allowed set.

### Chunk multipliers

For a paired wire, denote the first ratio's numerator and denominator roots by \(a_c=-\beta_c k_jx-\gamma_c\) and \(b_c=-\beta_ck_jgx-\gamma_c\). Suppose both betas are nonzero and the challenges differ. At most one cross-challenge equality between these roots holds identically as a function of \(x\). The identities \(a_1=a_2\) and \(b_1=b_2\) separately imply identical challenges. The two opposite cross identities together imply \(g^2=1\). Each accidental equality occurs at most once per column. Set aside pairs that have any accidental equality, at most \(4\cdot80=320\) pairs, and condition on arbitrary allowed masks there. In every remaining wire each ratio has a unique root.

For a nontrivial character \((\chi_1,\chi_2)\) of \(G=(F^\times)^2\), the character of the two ratios is a Dirichlet character of the monic linear polynomial \(X-u\), modulo the product of the distinct root factors. The unique root of a nontrivial \(\chi_c\) gives a nontrivial local character. Its \(L\)-polynomial has degree at most three, and its reciprocal roots have absolute value at most \(\sqrt q\). This includes possible imprimitive linear factors, which give reciprocal roots of absolute value one. The linear coefficient in the \(L\)-polynomial is the sum over the allowed wire values. Thus the magnitude of the corresponding multiplicative Fourier coefficient is at most \(3\sqrt q/(q-4)\). [Weil bound for Dirichlet characters over finite fields, Theorem 3.2](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.13057).

The eight independent wires in a chunk multiply those Fourier coefficients. Parseval and Cauchy–Schwarz give the distance from uniform on \(G\)
\[
\delta_{\rm chunk}\le \tfrac12\sqrt{|G|-1}
      \left(\frac{3\sqrt q}{q-4}\right)^8.
\]
Replacing the independent chunks on the retained pairs costs at most \(38{,}400\delta_{\rm chunk}<2^{-165}\). The replacement multipliers are independent for both challenges. If both challenge pairs coincide with nonzero beta, retain one challenge and duplicate its evaluations. If one beta is zero, its products are constantly one on success. For the remaining nonconstant scalar challenge, each ratio is a Möbius transformation whose allowed outputs exclude at most a constant number of elements of \(F^\times\). The corresponding scalar Fourier bound is at most the same bound. If both betas vanish, the permutation opening values are public constants.

### Linear evaluations of the permutation polynomials

The Lagrange polynomial for row \(h\in H\) is
\[
L_h(X)=\frac{h(X^n-1)}{n(X-h)}.
\]
A nonzero \(F\)-linear functional on the consistent evaluations of one polynomial induces a coefficient when applied to the evaluations of \(L_h\). This coefficient is \(h\) times a rational function of \(h\) with at most \(m\) distinct simple poles. A trace pairing at each quadratic point expands its contribution into terms at that point and its conjugate. Each nonzero evaluation coefficient contributes a nonzero residue because the corresponding point is outside \(H\). The poles cannot cancel, so the numerator is nonzero with degree at most \(m-1\). Such a coefficient vanishes on at most \(m-1\) rows. Replacing \(h\) by \(gx\) preserves the bound.

Now take a nonzero linear functional on the joint permutation openings after removing public constants and duplicates. At least one polynomial has a nonzero component. On at least \(3840-320-(m-1)\) retained pairs, its evaluation coefficient on one of the randomized rows is nonzero. In the uniform-chunk experiment the functional on that pair is a nonconstant multilinear polynomial of the independent chunk multipliers. The prefix, suffix, and full-product monomials are all distinct within each challenge. The two challenges use disjoint variables. Each coefficient is the corresponding Lagrange coefficient multiplied by \(C_c\ne0\).

For a nontrivial additive character of \(F\), the expectation over a nonconstant multilinear polynomial of this form has magnitude at most \(10/(q-1)\). Choose a multiplier variable occurring in a nonzero monomial. Its coefficient is a nonzero polynomial of degree at most nine in the other variables. It vanishes with probability at most \(9/(q-1)\) by Schwartz–Zippel. If that coefficient is nonzero, averaging the character over the selected variable has magnitude \(1/(q-1)\). Different pairs are independent. Fourier inversion and Cauchy–Schwarz now bound the distance from the uniform consistent law by
\[
\tfrac12 q^{20m/2}
\left(\frac{10}{q-1}\right)^{3840-320-(m-1)}.
\]
The bound holds for any allowed masks on the pairs set aside earlier. The scalar branches use the same argument with one surviving nonconstant challenge.

### Wire evaluations in the same experiment

Fix every paired mask and average over the ordinary masks. For a wire column, let \(m_W\le30\) be the number of scalar evaluation conditions at the 28 initial FRI positions and \(\zeta\). An allowed ordinary mask omits at most two values of \(F\), so a nontrivial additive character with a nonzero coefficient has magnitude at most \(2/(q-2)\). Every nonzero opening functional for this column has nonzero Lagrange coefficients on at least \(3838-(m_W-1)\) ordinary rows. The distance to uniform on the column's consistent evaluation space is at most
\[
\tfrac12 q^{m_W/2}
 \left(\frac{2}{q-2}\right)^{3838-(m_W-1)}.
\]
For fixed paired masks, the ordinary masks are independent across columns even under the success conditioning. The joint wire law is therefore a product of the column laws. Replacing all 135 column laws costs at most 135 times the displayed bound, less than \(2^{-239000}\) at \(m_W=30\). The same reasoning gives less than \(2^{-236150}\) even at \(m_W=60\). These losses are separate from division failure.
The permutation polynomials are independent of the ordinary masks. First replace the wires by uniform consistent evaluations independently of the paired masks. Then replace the permutation openings by their consistent uniform law, with the public branch relations maintained. At \(m=60\) the additive permutation estimate is less than \(2^{-171607}\), while the chunk bound is below \(2^{-165.09}\). The sum of these terms and the wire estimate is less than \(2^{-165}\). This fixed-challenge cost is separate from division failure.

## Challenge-dependent failure

For any fixed trace, including its masks, each frozen denominator vanishes for a \(1/q\) fraction of uniform challenges. The union bound yields \(2\cdot80n/q<2^{-37.6}\). The pinned prover batch-inverts all denominators, and the field inverse panics on zero (field/src/types.rs:129–160). In the ideal fixed-point experiment a simulator can omit failure at this cost and then use the direct-opening estimate. Conditioning on an event of probability \(1-\epsilon\) changes the unconditioned law by at most \(\epsilon\). Repeated attempts and transcript selection require separate accounting.

For a lower bound, suppose two valid witnesses for the same statement assign different values to \(d_0\) deterministic nonmask routed cells. Each of those cells has an abort line \(\gamma=-\sigma\beta-w\) for the first witness. Each sigma label occurs once, so the corresponding line is absent for the second witness. Exclude intersections with all nonmask abort lines for the second witness and overlaps among the chosen lines. At least \(d_0(q-80n-d_0)\) points remain. The first witness fails whenever the first challenge hits this event. The second witness can fail there only through a random mask or the independent second challenge. For each first challenge point in the event, their respective probabilities are at most \(80n/q\) and \(80n/q\). Thus in the second witness's accepting distribution the event has probability at least
\[
\frac{d_0(q-80n-d_0)}{q^2}\left(1-\frac{160n}{q}\right).
\]
It has probability zero in the first witness's accepting distribution. This is a statistical lower bound conditional on the existence of such witnesses. It neither exhibits a pair of witnesses for the registered statement nor gives practical recovery from a packet. Appendix A identifies this incompleteness and discusses the effect of Plonky2's base-field repetitions. [Haböck and Al Kindi, February 2025 revision, Appendix A](https://opencryptology.org/2024/1037/versions/20260428T172000Z.pdf#page=19).

## Width-neutral candidate for the failure loss

Replace the two \(F\)-valued challenge pairs by one pair \((\beta,\gamma)\) uniform in \(K^2\), retaining two independent quotient challenges. Represent each of the ten accumulator polynomials as two \(F\)-coordinate polynomials. The permutation oracle still commits 20 scalar columns, of which two are opened at the shifted point. The verifier checks both coordinate identities per transition separately before combining constraints. Multiplication by the quadratic basis structure constants does not raise the degree. At a quadratic opening point each coordinate evaluation is independently an element of \(K\), so the verifier and simulator need both coordinate evaluations. Combining them into the single value of a \(K\)-coefficient polynomial at that point would lose information. The change therefore keeps the leaf byte layout if the scalar oracle order, salts, FRI shape, quotient width, and encoding are kept. Recursive verification uses different arithmetic and could change the row counts and final packet size.

The ideal denominator failure bound becomes \(80n/q^2<2^{-102.6}\). If \(\beta=0\), all accumulators are constant on success. If both challenges lie in \(F\) with \(\beta\ne0\), the second coordinate is identically zero and scalar mixing applies. Otherwise define the two ratio roots \(a=-\beta k_jx-\gamma\) and \(b=-\beta k_jgx-\gamma\). The events \(a\in F\), \(b\in F\), and \(a=b^q\) each eliminate at most one first row \(x\) per column. The conjugacy condition has nonzero linear coefficient because \(\beta=g\beta^q\) with \(\beta\ne0\) would imply \(g^2=1\). So after freezing at most 240 pairs, all roots \(a,b\) are nonbase with distinct minimal polynomials.

For a nontrivial character \(\chi\) of \(K^\times\), \(h\mapsto\chi(h(a)/h(b))\) is a primitive even Dirichlet character modulo the product of those two quadratic polynomials. Its local character at each factor is nontrivial and it is trivial on constants. Its \(L\)-polynomial has degree at most three with factor \(1-u\) for evenness, and the remaining reciprocal roots have magnitude at most \(\sqrt q\). Its degree-one coefficient bounds the sum of \(\chi((t-a)/(t-b))\) over \(t\in F\) by \(1+2\sqrt q\). Parseval with \(G=K^\times\) and eight independent factors per chunk costs less than \(2^{-165}\) across all chunks. In the additive step, use the trace pairing on \(K/F\) to express each \(F\)-linear functional of the two coordinate row vectors as a linear function inside a trace. Each coordinate coefficient already includes the trace pairing for its own quadratic evaluation points. The resulting \(K\)-valued coefficient is zero only when both coordinate coefficients vanish. Hence the row zero-count bound remains \(m-1\) using a nonzero coordinate, with \(m\le60\) for each. The multilinear estimate then uses uniform variables in \(K^\times\).

The Appendix A complete construction directly mutes transitions with zero numerator or denominator. Muting an eight-column chunk by multiplying its transition by both chunk products raises its degree from nine to 25, exceeding the current quotient budget. Independent masks on the frozen permutation interpolants also require changed constraints or a degree increase. With nonzero denominators, the recurrence and initial value fix all accumulator values on \(H\), and those values determine every polynomial of degree below \(n\). Adding a multiple of \(X^n-1\) preserves those values and exceeds the degree bound.

The direct-opening proof freezes no cap, quotient value, FRI fold, or FRI digest. Conditioning on one can change the mask distribution. The fixed-point result supplies the input law for the independent overlapping-quotient and FRI masks in [the quotient and FRI proposal](PLONKY2_JOINT_QUOTIENT_FRI.md). In that experiment, use \(\zeta\notin H\cup D\), where \(D\) is the LDE coset. This avoids the quotient denominator and both FRI opening denominators on \(D\), since \(gD=D\). The excluded public event has probability \(9n/q^2\) under a uniform DEEP point. The joint statistical argument for the modified evaluation protocol still requires a concrete commitment and recursion argument before it applies to a deployed packet.
