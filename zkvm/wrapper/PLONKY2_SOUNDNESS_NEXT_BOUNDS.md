# Finite proximity bounds for the compact terminal profile

Independent scalar coefficients improve the FRI batching and folding bounds without adding proof fields. A newer affine combiner gives a stronger bound for the initial batch with one additional terminal coefficient. Both results use agreement above the Johnson threshold. For the existing seven-query schedule, neither supplies a 100-bit terminal soundness bound.

The analysis uses the proposed terminal protocol in [the masked opening proof](PLONKY2_MASKED_OPENING_SOUNDNESS.md). Let $K$ be quadratic Goldilocks, $Q=|K|$, $n$ the strict trace degree bound, and $N=2048n$ the initial domain size. Write $a$ for the agreement fraction. Use fold arities $8,8$ for $n=4096$ and $16,8$ for $n=8192$. The table below charges the work test for one fresh nonce trial, with 24 work bits and seven independent query indices. Adaptive trials, commitments, PLONK exceptions, and recursive extraction need their own bounds.

## Independent scalar coefficients

The constrained curve theorem in the masked opening proof applies at curve degree one. Fix two words $u,v$. Call a scalar $t$ exceptional if $u+tv$ agrees with a codeword on a set of density at least $a$ on which $u,v$ have no joint degree-bounded representatives. If more than $B(1,N,n,a)$ scalars were exceptional, take one such set for each. The constrained theorem gives a joint representation on one of these sets, a contradiction. This gives mutual correlated agreement for a line with error $B(1,N,n,a)/Q$. [Improved Proximity Gaps for Reed–Solomon Codes, Theorem 4.3](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf).

The same statement transfers from a line to an arbitrary affine combination. To see the finite factor, fix coefficient words $u_0,\ldots,u_\ell$, and let $f(x)=u_0+\sum_{j=1}^{\ell}x_ju_j$. Sample independent $x,b\gets K^\ell$ and $t\gets K$. Then $y=x+tb$ is uniform, and $b$ is uniform conditional on $y,t$. If $y$ has an exceptional support $A$, fix such a support as a function of $y$. Some $u_j$ with $j\ge1$ fails to restrict to the code on $A$. Otherwise $f(y)|_A$ in the restricted code would imply the same for $u_0|_A$. Hence $\sum_j b_j u_j|_A$ fails to restrict to the code with probability at least $1-1/Q$ over $b$. In that case $t$ is exceptional on the line $f(x)+t\sum_j b_j u_j$. Apply the line bound for each fixed $x,b$. The exceptional mass for $f$ is therefore at most $B(1,N,n,a)/(Q-1)$. [Bordage, Chiesa, Guan and Manzur, *All Polynomial Generators Preserve Distance with Mutual Correlated Agreement*, §2.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.24/LIPIcs.CCC.2026.24.html).

Use independent verifier-derived coefficients instead of powers in the initial batch, preserving coefficient one for $R$. Use the same method on the coefficient words of each fiber interpolant, with coefficient one for the constant term. At a fold this maps valid words of the parent degree bound to the original child degree bound. It supplies the same designated-support property needed in the path-weight argument. Uniform $R$ still makes the honest initial polynomial a uniform translate, so the terminal simulator uses the existing method. Derive the coefficients from distinct challenge coordinates of the tagged transcript. This changes verifier arithmetic and oracle calls. It adds no transmitted coefficients, evaluations or digests.

For each row below, “combined” is the negative logarithm of the sum of the batching term, the two folding terms, and the one-nonce query term $2^{-24}a^7$. The bound uses $B(1)/(Q-1)$ at the initial domain and the two folded domains.

| Trace degree bound | Agreement $a$ | Batch exponent | Two fold exponents | Query exponent with work | Combined |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4,096 | 0.040 | 78.46 | 81.46, 84.43 | 56.51 | 56.51 |
| 8,192 | 0.040 | 77.46 | 81.46, 84.43 | 56.51 | 56.51 |
| 4,096 | 0.023 | 64.14 | 67.42, 71.33 | 62.10 | 61.75 |
| 8,192 | 0.023 | 63.14 | 67.42, 71.33 | 62.10 | 61.50 |

## Affine multipliers at finite dimensions

The affine combiner $f(X)+(\alpha+\beta X)g(X)$ samples two coefficients in $K$. Its theorem uses an output degree at most $d$, input degrees at most $d$ and $d-1$ respectively, and permits one lost agreement coordinate. The coarse bound in Theorem 1.1 requires $N\eta^2\ge4/\rho$, where $\rho=d/N$ and $a=\sqrt{\rho}+\eta$. At $a=0.04$ and the terminal rate this requirement fails for both initial domains. The finite interpolation bound in Theorem 4.10 works for these domains. Its field hypotheses allow arbitrary finite fields, so the proof applies over quadratic Goldilocks. [Chiesa, Weissenberg, Yogev and Zheng, *Affine Combiners for Reed–Solomon Proximity Gaps*, §§4–5](https://arxiv.org/html/2611.15128v2).

Let $p$ be the product of the two fold arities, so $p=64$ or $128$. Set the aggregate strict degree bound to $n+p$, and put $A=\lceil0.04N\rceil$. With $m=1$ and interpolation cap $D_*=68$, the monomial parameter $M$ in Theorem 4.10 is 68 for each degree $d$ in the ten consecutive stages ending at $n+p-1$. The interpolation condition reduces to

$$
\sum_{j=0}^{68}(A-68-dj)(69-j)>69N.
$$

The left side decreases with $d$. At the highest degree it is 582,513,295 versus 578,813,952 for $n=4096$, and 1,165,133,655 versus 1,157,627,904 for $n=8192$. Substitution into the theorem with $B_*=\lceil(A+\sqrt{Nd})/2\rceil-1$ gives a persistent term at most $64/Q$ and a remaining term below $2^{-183}$ for each of the ten degrees. The equal-degree adjustment in Theorem 5.1 adds at most $35/Q$ per such round. These substitutions use $Q>\binom{N}{2}$.

One hypothetical batch first affine-folds the raw and divided-difference words. The repaired terminal has 208 openings, including two additional quotient openings. There are 206 distinct opened words, since two grand-product coordinates open twice. These 414 terms fit in 512 after padding with zero words. The equal-degree interleaving of Theorem 5.2 needs nine rounds and loses at most nine coordinates of common agreement. Let $P$ denote its combined output. Use a final asymmetric affine combiner $R+(\alpha+\beta X)P$ with fresh parameters, and sample $R$ uniformly from polynomials of degree less than $n+p$. The last step adds one more coordinate of possible agreement loss. The batch contribution is below $2^{-118}$, since nine equal-degree terms and one asymmetric term have leading coefficient at most $9(64+35)+64=955$ over $Q$. [Frozen proof widths and openings](PLONKY2_JOINT_MASK_COST.md).

The aggregate degree bound is divisible by both folds, so the final polynomial has exactly one more coefficient than the compact candidate. Initial raw and divided-difference words reconstructed by this argument can have degree up to $n+p-11$. Their common support still has at least $A-10$ points, which is enough to use the root-counting and Frobenius arguments with the larger degrees. The prefix lists must use the enlarged raw degree bound and support threshold $A-10$. The PLONK residual can be bounded conservatively by $9(n+p)$. The affine multiplier is public at each query. The simulator can sample the combined polynomial and solve for $R(x)$ as before, because $R$ retains coefficient one at the last step. The wider $R$ still occupies two committed coordinate words. The additional proof payload for this variant is one 16-byte extension coefficient. The existing scalar folding bounds and Johnson query threshold still govern the rest of the argument.

## Why the seven-query term remains

At rate $2^{-11}$, the Johnson agreement threshold is approximately $2^{-5.5}$. Even at that limit, the query term with 24 work bits has exponent $24+7(5.5)=62.5$. The batch and fold improvements above change their exceptional probabilities. They retain the same query threshold. To make the one-nonce query term at most $2^{-100}$ requires agreement at most

$$
2^{-76/7}\simeq 0.0005391062,
\qquad 2^{-11}\simeq0.0004882813.
$$

The needed margin above rate is about $0.000050825$. The calculation allocates the entire error budget to one term, before any other errors or adaptive attempts.

Manzur's powers-generator bound requires the unique-decoding condition and a generalized Johnson condition together. At terminal rate even a scalar line needs agreement greater than one half to use the unique-decoding condition. The list-size-dependent result addresses lines from an existing finite list-decoding guarantee. It gives no terminal list bound at the agreement required here. [Manzur, *Mutual Correlated Agreement and List-Decoding: Improvements and Separations*, Theorems 7.1 and 8.1](https://opencryptology.org/2026/2617.pdf).

The newer capacity theorems have a different scope. The revised ECCC 2026/164 theorem gives algorithmic list decoding over prime fields. ECCC 2026/169 also gives capacity-radius curve MCA with fixed positive slack and effective field-size and length conditions. Section 8.4 extends its geometric bounds to large characteristic when the characteristic exceeds both the message-degree parameter and its bound on the differential interpolant degree. This can in principle include quadratic Goldilocks. It still requires a verified finite-length threshold and quantitative exception count, and the algorithmic decoder is stated separately for prime fields. An estimate of the form $N^{C}/Q$ needs $C$ below roughly $28/23$ or $28/24$ even to give 100 bits for one loss term at these lengths. The paper does not give those finite terminal parameters. [ECCC 2026/164](https://eccc.weizmann.ac.il/report/2026/164/) · [ECCC 2026/169, Theorem 1.2 and §8.4](https://arxiv.org/html/2609.05870).

The next compact-profile experiment can use independent scalar coefficients while preserving the packet geometry. For a 100-bit target, evaluate a different query or proximity schedule and include its commitment and extraction costs. The affine-batch estimate alone predicts little improvement in the total terminal bound on the current schedule.
