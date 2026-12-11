# A capacity-conditional budget for the existing affine terminal

The implemented affine terminal could serve both requested modes. The mode
without a capacity premise uses the finite interpolation bounds. A smaller
conditional mode would keep the same coins, degrees and codec and replace the
proximity estimates with explicit finite hypotheses. This note gives the error
budget those hypotheses would have to meet. It supplies neither the hypotheses
as established facts nor a new soundness certificate.

Fix 4,096 trace rows, rate bits 11, folds `[3,3]`, derived fixed columns and
nine queries. The expanded strict degrees are `[4136,520,68]`; the three domain
sizes are `[2^23,2^20,2^17]`. Sixteen constant slots give 57 fixed columns and a
1,867,776-byte coefficient section if this application circuit fits. The actual
application fit remains unmeasured. The derived native payload ceiling is
38,878 bytes, or **39,147 bytes** with the modeled 269-byte application envelope.
The coefficient section must already be available to the verifier.

Let `q = 2^64 - 2^32 + 1`, `Q = q^2`, `n = 4096`, `N = 2^23` and `d = 4136`.
For initial agreement threshold `a`, the accounted query threshold is

\[
a_{\rm eff}=a+10/N+3/2^{20}+3/2^{17}.
\]

The first term charges the nine equal-degree batch levels and the asymmetric
mask level. The other terms charge the three levels in each fold. If `L` is a
valid list cap at every required initial commitment prefix, the existing
algebra and trial terms leave the following budget for all proximity failures:

\[
2^{-100}
-L\left(\frac{74n}{Q}+\left(\frac{134}{q}\right)^2
       +\frac{9d-1}{Q-n-N}\right)
-2^{-w}a_{\rm eff}^{9}.
\]

| Agreement `a` | Work bits `w` | Proposed list cap `L` | Necessary list floor | Remaining proximity budget |
| ---: | ---: | ---: | ---: | ---: |
| 0.004 | 32 | 512 | 285 | approximately `2^-102.093` |
| 0.004 | 36 | 512 | 285 | approximately `2^-101.683` |
| 0.006 | 36 | 256 | 181 | approximately `2^-101.105` |

The elementary list floor is
`floor((N-d+1)/(ceil(a*N)-10-d+1))`: codewords can share `d-1` positions and
receive disjoint additional agreement sets. Passing this necessary check does
not prove any proposed upper bound. Expected unbounded honest grinding costs
`2^w` attempts.

The missing capacity hypothesis must supply efficient enumeration of every
required wire, accumulator and quotient prefix list, with prescribed fixed
columns and the stated finite cap. It must also bound the exceptional challenge
tuples for each actual affine level. Outside those exceptions, every output
tuple and designated agreement support must have simultaneous input
representatives of the scheduled lower degrees on that same support after at
most one position is removed. The bound must apply jointly to all pairs sharing
the level's challenge triple and to the asymmetric mask level's challenge pair.
Ordinary list decodability alone gives no such reversal guarantee.

For example, at `a=0.006`, `w=36`, `L=256`, a proposed bound of `2^22/Q` per
level would fit the displayed residual across all sixteen levels. That is a
numerical requirement to investigate, not a justified estimate. Known
near-rate obstructions mean that a generic phrase such as “up to capacity”
cannot substitute for these finite statements.

These are unweighted terminal coefficients. Adaptive prefix budgets,
commitment and statement binding, concrete hash instantiation and the entire
recursive chain remain separate. Since the initial screen, the affine inner
verifier has passed a synthetic six-proof chain with 68 public words and
fresh-process replay. That run used an 8,192-row terminal and reduced
parameters. The 4,096-row application fit and capacity hypotheses in this
screen remain open. [Measured affine inner implementation](PLONKY2_INNER_AFFINE_IMPLEMENTATION.md)

The [finite-bound mode](PLONKY2_FIXED_COLUMN_PLAN.md) remains available without
these additional proximity premises.

## Repricing the measured 8,192-row geometry

The synthetic affine inner chain measured a terminal with 8,192 rows and 56
fixed columns. The registered coefficient section occupies 3,670,016 bytes.
Hold those circuit widths fixed when changing the terminal parameters for this
screen. The three transmitted initial rows have widths 139, 14, and 24 field
elements, and the codec transmits 165 extension openings. The rate-3 probe
with 13 queries and folds `[3,3]` emitted 41,937 bytes. The native codec
formula reproduces its 43,187-byte payload ceiling. [Measured geometry](PLONKY2_INNER_AFFINE_IMPLEMENTATION.md)

At rate bits 11 with nine queries and folds `[4,3]`, the strict degrees are
`[8256,520,68]` and the domain sizes are `[2^24,2^20,2^17]`. The first
frontier counts three private initial branches. Each fold leaf omits one
of its extension values. Applying the codec's frontier maximum gives the
following ceiling. [Native codec calculation](tools/plonky2_affine_measured_capacity.py)

| Bytes | Rate-3 measured profile ceiling | Rate-11 candidate ceiling |
| --- | ---: | ---: |
| Nonce, roots, openings, work index | 2,805 | 2,805 |
| Initial values | 18,408 | 12,744 |
| Initial frontiers | 11,925 | 14,025 |
| Fold values | 2,912 | 3,168 |
| Fold frontiers | 5,025 | 6,875 |
| Final polynomial | 2,112 | 1,088 |
| **Payload** | **43,187** | **40,705** |
| **With 269-byte modeled envelope** | **43,456** | **40,974** |

The rate-11 ceiling is 974 bytes above 40,000. The historical framed ledger
gives 41,055 bytes. At nine queries, the native layout saves 81 bytes from
query indices and row markers. The ceiling assumes a preinstalled coefficient
section. These are byte calculations on the measured geometry. No rate-11 proof
or retuned application fit is measured here. [Repricing results](results/plonky2-affine-measured-capacity.json)

For the candidate, take `a=0.006`, `L=256`, and `w=36`. With
\(N=2^{24}\), the effective threshold is
\[
a_{\rm eff}=a+10/N+4/(N/16)+3/(N/128)
             \approx 0.006027298927307129.
\]
The arithmetic residual before proximity failures is approximately
\(2^{-102.834062}\). A proposed allowance of \(2^{20}/Q\) at each of the
17 affine levels sums to approximately \(2^{-103.912537}\). Adding that
sum gives a terminal coefficient of approximately \(2^{-100.110652}\),
leaving 7.38% of the \(2^{-100}\) target. The necessary list floor is 181.
The list cap and exceptional-tuple allowance are unproved hypotheses. The
calculation precedes adaptive budgets, binding, and recursive composition.
[Conditional coefficient calculation](results/plonky2-affine-measured-capacity.json)
