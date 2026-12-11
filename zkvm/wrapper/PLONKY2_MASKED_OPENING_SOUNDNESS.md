# Soundness of the masked Plonky2 openings

The proposed FRI mask can be included in a proof of proximity with the existing fold geometry. The batch needs to check the raw oracle words as well as their divided differences. This adds no transmitted field elements. The argument below gives round-by-round soundness and decoding in the public-coin oracle model. Its proven numerical bounds fall short of the 100-bit target on the frozen schedule.

## The opening batch

Write $F$ for Goldilocks, $K/F$ for its quadratic extension, and $q=|F|$. The trace domain is a subgroup $H\subset F^\times$ of order $n$ with generator $g$. The evaluation domain $D$ is a disjoint multiplicative coset of size $N$ with $gD=D$. Define $C(D,n)\subset K^D$ as the Reed–Solomon code of polynomials of degree less than $n$. All evaluation words sent in the protocol are fixed once sent. The computation below also applies in a commitment model that provides that oracle interface.

The pinned verifier batches terms of the form $(f(x)-v)/(x-z)$. It tests degree less than $n$ for the batch. Even for an exact test, this degree bound allows the raw word to have degree $n$. For example, take $f(x)=x^n$ on $D$ and $v=z^n$. The divided difference is a degree-$(n-1)$ polynomial although the raw word belongs to no degree-less-than-$n$ polynomial. Adding the proposed mask $R$ of degree less than $n$ leaves this discrepancy. The prover pads the honest divided difference by one zero coefficient. The test permits every coefficient in the padded position. [Frozen source inventory and revision](PLONKY2_LEAF_ZK_AUDIT.md), `p2/fri/verifier.rs:140–159`, `p2/fri/oracle.rs:199–212`.

The prover sends its wire, permutation and quotient oracles in the existing order. It sends the two base-field coordinates of $R\in K^D$ under the quotient commitment. After those oracles are fixed, the verifier samples $\zeta\gets K\setminus(H\cup D)$ by rejection sampling. The prover supplies the prescribed openings at $\zeta$ and $g\zeta$. The verifier checks the quotient identities and then samples $\alpha\gets K$. Let $f_1,\ldots,f_b:D\to F$ be the distinct base-field words used in these identities and openings. Let $(f_{j(k)},z_k,v_k)$ for $1\le k\le e$ be the opening list, with $z_k\in\{\zeta,g\zeta\}$. Define the initial batch on $D$ by

$$
 V_\alpha(x)=R(x)+\sum_{j=1}^{b}\alpha^j f_j(x)
+\sum_{k=1}^{e}\alpha^{b+k}\frac{f_{j(k)}(x)-v_k}{x-z_k}.
$$

Static selector and sigma words may be included using the same rule. Their commitment must bind the fixed public polynomials. Every term uses data already present in the corresponding initial query. In the honest protocol $V_\alpha$ is the restriction of a polynomial of degree less than $n$. The verifier links it at each query to the prover's first FRI word. The two coordinates of $R$ supply a single $K$-valued word at exponent zero. The verifier does not request a DEEP opening of $R$.

## Correlated agreement and opening binding

For $0<a\le1$, a tuple of words and a tuple of polynomials agree on a set of density $a$ if they agree for every component at every point of a common set of size at least $a|D|$. Use a constrained correlated-agreement bound $B(E,N,n,a)$ for curves of degree at most $E$ over $K$. Its interface is as follows. Fix coefficient words $u_0,\ldots,u_E\in K^D$. For each parameter $z$ in a set $S\subset K$, fix an agreement set $A_z\subset D$ of density at least $a$ on which $\sum_{j=0}^{E}z^ju_j$ equals some codeword in $C(D,n)$. If $|S|>B(E,N,n,a)$, there is a $z\in S$ on whose designated set $A_z$ the coefficient words jointly agree with a tuple of codewords. The designated sets may depend on the parameters. This property is stronger than the existence of some joint agreement set of density $a$.

An explicit unconditional choice for $a>\sqrt{\rho}$, with $\rho=(n-1)/N>0$, follows from Theorems 4.2–4.3 of [Improved Proximity Gaps for Reed–Solomon Codes](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf). Write $m=\max(3,\lceil\sqrt\rho/(a-\sqrt\rho)\rceil)$. One can take the ceiling of

$$
 E\left[\frac{2(m+1/2)^5+3(m+1/2)(1-a)\rho^3}{\rho^{3/2}}N
        +\frac{m+1/2}{\sqrt\rho}\right].
$$

For the opening batch fix the prefix through the opening claims. The coefficient words are the committed $R$, the raw words, and their divided differences computed from that prefix. Suppose more than $B(b+e,N,n,a)$ choices of $\alpha$ yield a codeword agreeing with the batch on a set of density at least $a$. The theorem gives a common set $A$ on which all coefficient words have degree-less-than-$n$ representatives. Write $F_j$ for the raw representatives and $Q_k$ for the divided-difference representatives. If $aN>n$, then on $A$

$$
 F_{j(k)}(x)-v_k=(x-z_k)Q_k(x).
$$

The difference polynomial has degree at most $n$ and vanishes at more than $n$ points. It is identically zero, so $F_{j(k)}(z_k)=v_k$. Also $F_j\in F[X]$. Its coefficientwise Frobenius conjugate agrees with it wherever $F_j(x)=f_j(x)\in F$ for $x\in D\subset F$, so their difference is zero by the root bound. The same joint support determines a $K$-polynomial representative of $R$. Its coefficients may be arbitrary subject to the degree bound. This proves compatibility with a single tuple on a common support for the current opening claims. In the list-decoding regime the same committed words can admit multiple nearby tuples.

The raw term proof also handles heterogeneous degree bounds. Suppose $d_j\le n$ is the strict degree bound for $f_j$. Include both $f_j(x)$ and $x^{n-d_j}f_j(x)$ at different exponents when $d_j<n$. On a common support of size greater than $2n-d_j-1$ their decoded polynomials satisfy the shifted identity everywhere. The degree-less-than-$n$ bound on the shifted representative then enforces $\deg F_j<d_j$. This is an optional rule for a different geometry. A single shifted divided difference would require a separate divisibility argument and would not directly yield this conclusion.

## Following the FRI queries

The first FRI word $G_0$ on $D_0=D$ is sent after $\alpha$. For a fold of arity $r_i$, the prover has already sent $G_i$ before the verifier samples $\beta_i\gets K$. Put $D_{i+1}=\{x^{r_i}:x\in D_i\}$ and $n_{i+1}=n_i/r_i$ with $n_0=n$. These are integers for the schedules considered here. On each fiber over $y\in D_{i+1}$, interpolate $G_i$ by the unique degree-less-than-$r_i$ polynomial. Write its coefficient words on $D_{i+1}$ as $c_0,\ldots,c_{r_i-1}$. The required value of $G_{i+1}(y)$ is $\sum_j\beta_i^j c_j(y)$. The prover sends $G_{i+1}$ after $\beta_i$ or sends the final polynomial of degree less than $n_{i+1}$ if this is the last fold. Each query path checks the initial link and each successive fold. This is the order in `p2/fri/prover.rs:94–140` and `p2/fri/verifier.rs:181–237`.

For a fixed prefix with $G_i$ sent, assign each $y\in D_i$ weight $w_i(y)$ equal to the fraction of initial positions in its fiber that pass all links to $G_i$. Thus $0\le w_i\le1$. The weight of a set is the sum of these weights divided by $|D_i|$. Call the prefix good if a polynomial of degree less than $n_i$ agrees with $G_i$ on a set of weight at least $a$.

Fix a prefix that fails this condition. For each fold challenge for which a possible prover response gives a good next prefix, fix one such response and one of its agreement sets $A_{\beta_i}$. Delete points of weight zero. Each retained point equals the required fold value and the claimed low-degree evaluation. The remaining set has unweighted density at least $a$ since every point weight is at most one. If more than $B(r_i-1,|D_{i+1}|,n_{i+1},a)$ challenges permit such a response, constrained agreement gives codewords $C_j$ for all the fiber coefficient words on one such set. Then $\sum_{j=0}^{r_i-1}X^j C_j(X^{r_i})$ has degree less than $n_i$ and agrees with $G_i$ on the full preimage of that set. The preimage has weight at least the child set's weight, since successful folded paths already pass the earlier links. This contradicts the condition on the parent prefix. The argument also covers the final polynomial as the last child word.

For the initial link, a good prefix at $G_0$ supplies a set of density at least $a$ on which $V_\alpha=G_0$ and $G_0$ agrees with a codeword. If no joint tuple of raw representatives agreeing with the opening claims exists, at most $B(b+e,N,n,a)$ batching challenges permit such a prefix. This follows from the opening argument applied to the designated sets from the successful candidate prefixes. At the final polynomial, a prefix that fails the good condition has fewer than $aN$ fully accepting query paths. For $t$ independent uniform initial draws, its query acceptance probability is less than $a^t$. The resulting round losses are bounded before the next challenge is sampled. This argument follows the path-weight method for FRI [Fiat–Shamir Security of FRI and Related SNARKs, §5](https://opencryptology.org/2023/1071).

## Permutation and quotient soundness before FRI

The wire oracle precedes $(\beta,\gamma)\gets K^2$. Put $P_0(X)=Z(X)$, $P_c(X)=Z(gX)$, and let $P_1,\ldots,P_{c-1}$ be the intermediate products, where $c$ is the number of routed wire chunks. Let $I_j(X)=k_jX$ and $\Sigma_j(X)$ be the public identity and sigma polynomials. For each chunk $J_i$, impose the coordinate equations of

$$
 P_i(X)\prod_{j\in J_i}(W_j(X)+\beta I_j(X)+\gamma)
 =P_{i+1}(X)\prod_{j\in J_i}(W_j(X)+\beta\Sigma_j(X)+\gamma)
$$

on $H$, and impose $Z(1)=1$. The two coordinate polynomials of each $K[X]$ accumulator use the basis $1,\theta$ for $K/F$. At any $z\in K$, evaluate both coordinates in $K$ and perform coefficient-field multiplication in $K\otimes_F K$. The map sending $\theta\otimes1$ to $1\otimes\theta$ collapses a two-dimensional $K$-algebra to one dimension. Checking its image would not enforce both coordinate identities.

Fix wire polynomials before the permutation challenge. Let $s$ be the number of routed columns and put $w=sn$. Each of the $w$ denominator factors at trace rows vanishes for one value of $\gamma$ at each fixed $\beta$. The probability of a denominator zero is at most $w/q^2$. Off this event, multiply the chunk recurrences across a row and then across the cycle. The initial value 1 and periodicity imply that the total identity and sigma products are equal at $(\beta,\gamma)$. If the wire values violate a copy cycle, the two bivariate products differ as polynomials in $(\beta,\gamma)$. Indeed their monic linear factors in $\gamma$ label all routed cells. The fixed label permutation and distinct identity labels imply that equality of the factor multisets would enforce equality of the wire values at every copy edge. The coefficient of $\gamma^w$ cancels, and the total degree of the difference is at most $w$. Schwartz–Zippel bounds equality for a fixed bad wire tuple by $w/q^2$. It suffices to charge $2w/q^2$ for the two possible events. For a terminal profile, repartition 37 routed wires into $8,8,7,7,7$ if the privacy proof also needs seven factors per chunk.

Every permutation numerator has degree at most $9(n-1)$ for chunk widths at most eight. Coordinate multiplication only forms linear combinations of products of the same degree. The initial constraint is multiplied by the first Lagrange selector, of degree $n-1$. The frozen gate selectors use degree-limited groups to keep the circuit constraints within $9(n-1)$. Assume the registered circuit has no additional constraints beyond this bound, and check that condition for a new registration. [Frozen source inventory](PLONKY2_LEAF_ZK_AUDIT.md), `p2/plonk/circuit_builder.rs:1152–1157`, `p2/gates/selectors.rs:103–159`.

Let $C_0,\ldots,C_{J-1}\in F[X]$ be the ordered scalar constraints with those degree bounds. The verifier samples two independent $F$-valued challenges after the permutation oracle, each to combine the same list with distinct consecutive powers. A fixed list containing a violated constraint at a trace row $h\in H$ gives a nonzero polynomial of degree at most $J-1$ in the combination challenge at $h$. Both combined constraints vanish on all rows with probability at most $((J-1)/q)^2$. The choice of $h$ may depend on the wire and product representatives, which are fixed before the two challenges.

For a quotient masking parameter $u$ with $8u\le n$ and $u\le n-u$, the nine offsets are $0,n-u,\ldots,7(n-u),7n$. The early adjacent gaps are $n-u$ and the last gap is $7u$. The intervals of length $n$ cover $[0,8n)$. A degree-less-than-$u$ boundary mask shifted by either kind of gap stays below degree $n$. The two adjacent updates cancel exactly. For any decoded chunks of degree less than $n$, the reconstructed polynomial $T$ has degree less than $8n$, including for malicious chunks. A residual $C(X)-(X^n-1)T(X)$ has degree at most $9n-1$. A nonzero residual vanishes at a uniform $\zeta\gets K\setminus(H\cup D)$ with probability at most $(9n-1)/(q^2-n-N)$. If the combined row constraints do vanish identically on $H$, division gives a quotient of degree at most $8n-9$. Setting $u=30$ covers the leaf opening budget, and $u=9$ covers seven terminal initial queries and one extension point.

## Decoding lists and chronology

To apply these algebraic checks in the list-decoding regime, fix $a$ with $aN>n$. At any oracle prefix enumerate the tuples of degree-less-than-$n$ representatives which jointly agree with the transmitted words on at least $A=\lceil aN\rceil$ positions. Use only the words already fixed at that prefix. Projection of a tuple to an earlier prefix preserves the common support. Write $\bar a=A/N$ and $\rho=(n-1)/N$. Distinct tuples agree with each other at at most $n-1$ points. For a list of $L$ tuples, trim each support to size $A$ and count the multiplicity of each domain point in these sets. Cauchy–Schwarz gives $L^2\bar a^2\le L\bar a+L(L-1)\rho$. Hence every prefix list has size at most

$$
 L_* = \left\lfloor\frac{\bar a-\rho}{\bar a^2-\rho}\right\rfloor\qquad(\bar a^2>\rho).
$$

The bound is for lists of joint tuples, independent of the number of columns. Enumeration suffices for information-theoretic soundness. A polynomial-time decoder in the size of the explicit oracles can list-decode each component, then recover joint candidates without enumerating their Cartesian product. Process the components in order. Intersect each surviving support with each full agreement set from the next component list. Retain supports of size at least $A$. The same list bound holds for every prefix of components, so at most $L_*^2$ intersections per component are needed. Reed–Solomon list decoding in the open Johnson regime and support intersections suffice at the fixed $a$ values below.

Use the wire prefixes list before sampling the permutation challenge, the joint wire/product list before sampling the two quotient challenges, and the joint wire/product/chunk list before sampling $\zeta$. Include fixed public columns using their prescribed values. At each step mark an exceptional challenge if any applicable tuple in that prefix list exhibits the corresponding algebraic failure. The bounds above and a union over at most $L_*$ candidates per step give a total exception bound

$$
 \epsilon_{\mathrm{alg}}\le L_*\left(\frac{2sn}{q^2}+\frac{9n-1}{q^2-n-N}
                              +\left(\frac{J-1}{q}\right)^2\right).
$$

For the $\zeta$ round, it suffices to check one nonzero residual per tuple. If an opening matches a tuple outside these exceptional events and the quotient check accepts, both residuals vanish identically. The quotient combination rules then imply that each constraint vanishes on $H$. The permutation rule and fixed labels imply the copy constraints. Values of the decoded wire polynomials on $H$ give a satisfying assignment, subject to the registered gate and public-input encoding semantics. The residual bound uses the size of the restricted DEEP sampling set.

The oracle decoder can return any joint tuple fitting the openings whose recovered assignment satisfies the public relation. Outside the algebraic exceptions, any compatible tuple suffices. If none exists, the initial batch exception bounds a transition to a good prefix, and the FRI round bounds govern later transitions. Thus the probability of accepting in the public-coin oracle experiment without a satisfying decoded assignment is at most

$$
 \epsilon_{\mathrm{alg}}+
 \frac{B(b+e,N,n,a)+\sum_i B(r_i-1,|D_{i+1}|,n_{i+1},a)}{q^2}+a^t.
$$

One may instead charge each exceptional step when its verifier message is sampled. The query exception is charged on the fixed prefix ending at the final polynomial. This proof of a prefix bound does not by itself instantiate a straight-line extractor for Merkle caps or the existing shared duplex. Those interfaces are needed in addition to oracle decoding. [Recursive soundness audit](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md) and [round-by-round knowledge soundness and the BCS transform](https://opencryptology.org/2023/1071).

## Stock inner stages with degree slack

The degree discrepancy in the stock opening test does not by itself imply a failure of trace extraction. Use the stock batch with the successive powers in `p2/fri/verifier.rs:140–159` and `p2/util/reducing.rs:53–100`. When the correlated-agreement theorem gives a degree-less-than-$n$ representative $Q_k$ of each divided difference on a common set, define the raw representative by $v_k+(X-z_k)Q_k(X)$. It has degree at most $n$. If several divided differences refer to the same raw word, these representatives agree on the common set. More than $n$ points imply that the representatives coincide everywhere. The Frobenius argument also holds with more than $n$ points. Each reconstructed polynomial thus has the claimed openings and the correct base-field coefficients. The extra permitted term can be a multiple of $X^n-1$. Evaluating the representatives on $H$ still supplies the row values for extraction.

For this variant, use $\rho=n/N$ in the prefix list bound for the raw representatives. The tested FRI code still has dimension $n$. The canonical quotient with eight decoded chunks at offsets $0,n,\ldots,7n$ has degree at most $8n$. Gate numerators have degree at most $9n$ since the degree count for each multiplicand can increase to $n$. The permutation numerator and the quotient residual likewise have degree at most $9n$. Charge $9n/q^2$ for one fixed nonzero residual. The original two permutation repetitions sample independent base-field pairs after the wire commitment. For a fixed invalid wire tuple, each pair must produce either a zero denominator or equality of the two product polynomials if all row constraints hold. Each pair hits that union with probability at most $2sn/q$. The probability that both pairs do so is at most $(2sn/q)^2$. Use that bound in place of $2sn/q^2$ in the algebraic ledger. The two independent quotient-combination challenges still combine the same full constraint list. [Frozen Plonky2 source inventory](PLONKY2_LEAF_ZK_AUDIT.md), `p2/plonk/vanishing_poly.rs:74–160`.

The strict raw degree check in the repaired batch is a sufficient rule that preserves the stated commitment degree. The stock inner stages can instead use the larger decoding bound for the trace-extraction argument. This only addresses the algebraic degree discrepancy. The proof for an actual inner verifier also needs its full registered constraint list and a matching transcript, commitment and extraction analysis.

For the stock leaf with $s=80$, $n=2^{19}$ and $a=0.40$, the list bound gives $L_*=7$. The stock permutation term $L_*(2sn/q)^2$ is about $2^{-72.55}$. A tighter FRI proximity bound alone therefore would not make this particular ledger a 100-bit chain argument. This is an upper bound for the algebraic exception charged by this proof, and it does not establish an attack with that probability.

## Concrete interpretation

The table uses the existing query and work counts. Work credit shown here assumes one fresh independent work response and fresh queries for a nonce trial on a fixed prequery prefix. It multiplies the query term by $2^{64-B}/q$ for $B$ work bits. It does not reduce the batching, folding or algebraic terms. An implementation using the same challenge block for work and indices needs the specified joint sampling law and a bound for adaptive trials. For a uniform Goldilocks draw reduced modulo $N$, add at most $1/q$ to the native per-query probability. The relaxed recursive decomposition adds at most $(2^{32}-1)/q$ on top of that in the frozen profiles. [Exact index and work rules](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md).

| Geometry | Agreement $a$ | Query exponent $-t\log_2 a$ | With one independent nonce trial | Limiting Johnson query exponent with work |
| --- | ---: | ---: | ---: | ---: |
| Leaf, $n=2^{19}$, rate $1/8$, 28 draws | 0.40 | 37.01 | 53.01 | 58.00 |
| High-rate layer, $n=2^{12}$, rate $1/128$, 12 draws | 0.125 | 36.00 | 52.00 | 58.00 |
| Terminal, $n=2^{12}$ or $2^{13}$, rate $1/2048$, 7 draws | 0.04 | 32.51 | 56.51 | 62.50 |

The limiting column takes $a$ toward $\sqrt{(n-1)/N}$ and rounds to two decimal places. The curve bound deteriorates at the limit. For example, applying the displayed bound with $b+e\le520$ costs about $2^{-76.04}$ at the leaf's table value and $2^{-69.44}$ at the $2^{12}$ terminal's table value. These are bounds for this proof method. A 100-bit capacity-style argument would need a suitable finite-parameter constrained-agreement statement for the actual domains and curves, adequate list and extraction bounds, and separate losses for the transcript, work attempts and recursion. The generic up-to-capacity conjectures in the older literature cannot supply this premise. [Crites and Stewart, On Reed–Solomon Proximity Gaps Conjectures](https://opencryptology.org/2025/2046). [DEEP-FRI](https://arxiv.org/abs/1903.12243) adds out-of-domain sampling to the fold protocol. The two PLONK opening points here do not instantiate those extra fold rounds.

## Compatibility with the restricted privacy experiment

The proposed paired rows must explicitly register their copy edges. The restored builder's `generate_copy` call creates a witness generator, while `connect` records the constraint used to construct the sigma permutation. Use `connect` between the designated cells of each new paired row in each routed column, in addition to assigning both cells the same random value. The pairing argument requires these sigma cycles and therefore concerns the repaired profile. [Frozen source inventory](PLONKY2_LEAF_ZK_AUDIT.md), `p2/plonk/circuit_builder.rs:514–533,948–973,1010–1030`.

In the independent-coin evaluation experiment, conditioning on the witness polynomials and verifier coins through batching leaves the honest mask $R\gets K[X]_{<n}$ uniform. The revised batch polynomial is its translate by a fixed degree-less-than-$n$ polynomial. A simulator can therefore sample the batch polynomial first, compute its FRI disclosures and use the simulated raw and DEEP values to solve the initial equation for $R(x)$ at every queried position. The raw terms use the same positions that the previous simulator already produces. Quotient reconstruction may additionally need latent $Z(gx)$ evaluations. The leaf needs at most 60 scalar conditions per grand-product coordinate and the seven-query terminal needs at most 18. The boundary masks only need to cover the quotient points themselves. The common evaluation algebras include conjugacy conditions, so duplicate and base-field DEEP points add no exceptional branch other than the specified domain test. [Joint evaluation experiment](PLONKY2_JOINT_LEAF_SIMULATION.md) and [quotient mask kernel calculation](PLONKY2_JOINT_QUOTIENT_FRI.md).

For a terminal version, the proposed schedule in this experiment is 32 ordinary random rows and 240 paired rows, using chunk widths $8,8,7,7,7$. The proof of the [direct-opening law](PLONKY2_JOINT_PERMUTATION.md) sets aside at most $3\cdot37=111$ pairs in a nonbase challenge branch. For each retained pair the chunk bound uses the Fourier coefficient $(1+2\sqrt q)/q$ from each independent wire. With at least seven factors its distance is at most $\tfrac12\sqrt{q^2-2}((1+2\sqrt q)/q)^7$. Summed over at most 1,200 chunks the loss is below $2^{-143}$. The scalar branch with both challenges in $F$ satisfies the same bound. The additive argument has at least $240-111-(18-1)=112$ pairs with a nonzero Lagrange coefficient and at most $10\cdot18$ output coordinates. Its distance is bounded by $\tfrac12 q^{90}(5/(q^2-1))^{112}$ in the extension branch. The scalar branch has at most $5\cdot18$ output coordinates and additive-character denominator $q-1$, which also gives a negligible loss at these parameters. The ordinary rows give distance at most $135\cdot\tfrac12 q^{9/2}(2/(q-2))^{24}$. Uniform rejection sampling for the DEEP point excludes $H\cup D$ exactly. Charging denominator failure gives terminal restricted-view error at most $37n/q^2+2^{-142}$, below $2^{-109}$ for $n\le8192$.

This schedule occupies 512 rows. The stock blind builder would instead require 3,307 rows at $n=4096$ and 5,995 at $n=8192$, because it counts the FRI disclosures against the trace masks. Using the 512-row schedule requires a distinct profile and a rebuilt terminal circuit. [Frozen source inventory](PLONKY2_LEAF_ZK_AUDIT.md), `p2/plonk/circuit_builder.rs:868–975`.

This applies to the restricted view with independent evaluation points and fresh coins. Merkle caps and transcript state depend on $R$ and the other masks. The terminal transcript proof gives the joint simulation in a tagged programmable random-oracle interface. Soundness of the registered source statement still needs extraction through every earlier verifier. [Terminal transcript simulation](PLONKY2_FULL_TRANSCRIPT_ZK.md).

The frozen proof and registration remain unchanged. For the proposed profile, decide whether to accept the proven oracle-model soundness bounds or change the proximity protocol and remeasure the full chain. Repartition terminal permutation chunks before using the terminal privacy estimate. If the inner circuits remain stock, account for their degree slack and the base-field permutation term independently of terminal privacy.
