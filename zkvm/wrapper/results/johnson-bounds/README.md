# BCHKS25 versus BCGM26 on the wrapper geometry

**Security-accounting qualification:** the subsequent
[multilinear transfer audit](../../BCHKS_MULTILINEAR_TRANSFER.md) identifies an
unresolved whole-fold grinding discount in the shared ledger. The numerical
comparison below is reproducible, but its profiles are not certified against
the actual adaptive fold transcript by that ledger. The explicit-bound
dominance result itself does not depend on resolving that discount.

BCGM26's explicit Johnson bound does not improve this comparison. Its broader
generator theorem has a worse numerical error on every stage in the grid.
Keeping the better of the two explicit bounds leaves the existing accounting
unchanged. The rerun gives:

| Analysis | Outer submission | With shared-mask join and four-element cap |
|---|---:|---:|
| BCHKS25 / existing recurrence | 288,512.28 B (281.750 KiB) | 293,255.58 B (286.382 KiB) |
| Pointwise minimum with BCGM26 | Same | Same |
| BCGM26 alone | No admissible profile | No admissible profile |

These are expected complete-submission costs, not emitted proofs. The join
still adds 4,743.30 B. The mixed-source Canopy composition remains unproved;
the table does not grant it a complete security certificate.

## Exact statements and conventions

Sources inspected, including the rendered equations:

- BCHKS25, *On Proximity Gaps for Reed–Solomon Codes*, November 11, 2025,
  [Theorem 4.6, pp. 28–29](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf).
- BCGM26, *All Polynomial Generators Preserve Distance with Mutual Correlated
  Agreement*, [ePrint 2025/2051](https://eprint.iacr.org/2025/2051), May 19, 2026
  revision, Definition 9.1 and Theorem 9.2, p. 40. The official metadata was
  accessible; the PDF was obtained from the
  [archived full-paper mirror](https://opencryptology.org/2025/2051/versions/20260915T125246Z.pdf).

Local copies and SHA-256 hashes are retained in `sources/` and
`source-hashes.json`. Canopy's implementation is pinned at
`912805679047e1a53fb1df6ed3af2b31674c12db`; its
`vendor/whir/src/protocols/params/regime.rs` implements the BCGM26 expression
with multiplicity 10. The Python check reproduces that expression independently.

Write D for the strict degree bound, n for the RS evaluation-domain size,
rho = D/n, Q for the challenge-field order, and gamma for the allowed distance.
For our query accounting gamma = 1 - sqrt(rho) - eta, with eta > 0.

BCHKS25 uses the reduced rate r = (D-1)/n. Its Theorem 4.6 bounds the number
of exceptional seeds for a powers combination of M+1 fixed words. Dividing by
Q gives

    epsilon_B = M/Q * [ (2 t_B^5 + 3 t_B gamma r) n/(3 r^(3/2)) + t_B/sqrt(r) ],
    t_B = m_B + 1/2,
    m_B = max(ceil(sqrt(r)/(1-sqrt(r)-gamma)), 3).

This is the stronger agreement statement quantifying over all sufficiently
large agreement sets, not merely ordinary distance preservation. The factor
two in the denominator of the multiplicity in other BCHKS25 statements does
not belong in Theorem 4.6. Hypercat uses the expression above, including the
reduced-rate correction.

BCGM26 uses the ordinary rate rho = D/n. For a polynomial generator with
linearly independent coordinate polynomials P_j(X_1,...,X_s), set
d_i = max_j deg_{X_i}(P_j). The explicit bound is

    epsilon_C = (sum_i d_i)/Q * (m_C+1/2)^7 n^2/(3 rho^(3/2)),
    m_C >= 3,
    gamma <= 1 - (1 + 1/(2 m_C)) sqrt(rho).

Thus valid slack satisfies eta >= sqrt(rho)/(2 m_C). Bounds above one may be
capped at one. No claim of security follows from the name or publication year:
the relevant difference here is linear versus quadratic dependence on n.

For a powers generator, sum_i d_i = M. For an arity-A multilinear equality
generator, it is log2(A). Hypercat's `fold_evaluation_row` evaluates the latter:
each coordinate mixes a pair as `(1-r_i) low + r_i high`. Constraint batching
uses powers. BCGM26 therefore covers the relevant algebraic generator shapes.
Applying a fixed-word MCA theorem to the complete interactive transcript also
requires the protocol's conditioning and round-by-round argument; the theorem
alone is not a complete WHIR or Canopy proof.

## Why optimizing BCGM26 slack cannot rescue this grid

The exported grid fixes the original 2^24 message dimension, Goldilocks
quadratic challenge field, source log blowup 1..3, arity 4/8/16, terminal log
dimension 1..12, mask log blowup 11..14, and 24/26-bit fold/query grinding.
It requests 101 transparent bits before the outer 100-bit ledger.

There are 108 geometry requests, of which 39 satisfy the backend geometry
constraints. Their four mask choices give 156 structurally possible profiles.
All fail the following necessary condition for BCGM26-only accounting.

The smallest possible first-fold BCGM26 expression in the grid occurs at
A=16 and source log blowup 1: D_fold=2^20, n_fold=2^21, rho=1/2. Multiplicity
3 minimizes its error over all permitted multiplicities, even before charging
the queries required by that slack. Granting all 24 fold-grinding bits gives:

| Generator factor | Best bound, m=3 | Canopy's m=10 |
|---|---:|---:|
| 1: optimistic single affine challenge | 97.433 bits | 86.339 bits |
| 4: actual multilinear degree sum | 95.433 bits | 84.339 bits |
| 15: powers-combination factor | 93.527 bits | 82.432 bits |

Even the optimistic single-affine column misses 100 bits. Increasing m makes
this bound worse. Changing later queries, terminal size, or mask size cannot
repair this first-fold accounting term. This is a limitation of this explicit
bound with these fixed parameters, not evidence of an attack or a bound on
the protocol's actual security. A larger field or more grinding is outside
this matched comparison.

## A uniform check for using different bounds at different stages

Rejecting BCGM26 at the first fold alone would not rule out using it later.
We therefore compare it to BCHKS25 at every fold and powers-combination stage,
for every valid slack, rather than sampling a few multiplicities.

Let t = m_C + 1/2 >= 3.5. The BCGM slack condition implies

    m_B <= 2 m_C + 1,
    t_B <= 2t + 1/2 <= c t,  where c = 15/7.

This deliberately loose inequality also permits real-valued m_C. Since
0 < gamma < 1, dividing the explicit error expressions yields the lower bound

    epsilon_C / epsilon_B >=
        (M_C/M_B) * n * 3.5^2 * (r/rho)^(3/2)
        / [2 c^5 + 3 c r (1+1/n)/3.5^4].

Here M_B and M_C are the respective generator factors. At folds we give BCGM26
the favorable M_C=log2(A), while retaining the backend's M_B=A-1. At powers
combinations the common factor cancels. All exported fold degree bounds are
at least four, so r is positive; the smallest folded RS length is 8,192.

The minimum of this conservative ratio over all valid geometries and all
their stages is **480.873**. It occurs at the final fold of arity four, initial
log blowup one, terminal log dimension two. Thus BCGM26's displayed error
expression is over 480 times larger everywhere in this grid, even with its
favorable multilinear factor. A pointwise minimum cannot improve the slack,
query schedule, or admit an additional geometry under the existing recurrence.
The same conclusion holds if vacuous expressions are capped at one.

This is a comparison of the two specified explicit expressions. It does not
rule out improving BCHKS25's own multilinear accounting using BCGM26's
generator transformations, other theorems, or a different protocol schedule.

## Reproduction and scope

From the monad repository root:

```powershell
cargo run --release --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin johnson_bound_geometry -- zkvm/wrapper/results/johnson-bounds/geometry.json
cargo run --release --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin canopy_johnson_shapes -- zkvm/wrapper/results/johnson-bounds/bchks25/backend-shapes.json
python zkvm/wrapper/tools/canopy_johnson.py zkvm/wrapper/results/johnson-bounds/bchks25
python zkvm/wrapper/tools/johnson_bounds.py
```

The Rust binaries export actual backend geometry and rerun the original
Johnson size sweep. The Python comparison checks the first-fold obstruction,
the uniform dominance inequality, Canopy's formula, and exact equality with
the prior complete-size accounting. The inherited accounting also checks the
small-tree frontier model and reproduces all 58 prior capacity-cost rows.
There are still 50 admitted BCHKS25 outer profiles; the smallest uses arity
eight, source log blowup two, terminal log nine, and mask log blowup fourteen,
with main query counts 82/65/40/29/23 and 12 mask queries.

No BCGM26 backend mode was added: its necessary first-fold test rejects every
candidate, and the uniform check excludes a benefit from local substitution.
Production parameters and proof paths are unchanged. No proof generation or
performance benchmark was needed for this comparison.

The next useful investigation is whether BCGM26's generator-transformation
toolbox can transfer the tighter BCHKS25 affine bound to the actual multilinear
fold, with a smaller degree factor and correct transcript conditioning. That
is a distinct accounting improvement, not a substitution of Theorem 9.2's
quadratic bound.
