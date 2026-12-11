# Johnson parameters for the full wrapper

The public-second wrapper can use proved Johnson-regime bounds for both the
main code and the masks. With the current main storage geometry, a screened
profile has a deterministic complete-submission bound of **164,360 bytes
(160.5078125 KiB)** and expected size 159,017.41 bytes. Its normalized event
coefficient is 104.7922 bits, meeting the frozen v2 target of 104.7807 bits.
This removes the two main-code capacity hypotheses; it increases communication
because the main source needs substantially more row queries.

These are parameter and wire calculations, not a new production profile or an
emitted proof. The finite search does not establish an optimum. The protocol
transfer is detailed in [the Johnson proof audit](SMALL_WRAPPER_JOHNSON_PROOF.md).
The classical programmable random-oracle, independent AES-256 ideal-cipher,
and randomness models remain. No curve or lattice assumption is added.

## Compared parameter choices

All rows use a 2^24-element main message, four arity-16 stages, public second
MulPerm sumcheck, private pool 211, static mask width 4, mask domain 2^16,
uniform 30-bit tickets, and the existing query budget 2^100. Uncompressed
rows retain 57 ticket slots. Proposed terminal compression adds three slots.
The reported bits describe the ledger's normalized error coefficient; they
are not an unconditional security level or a measured attack cost.

| Main-domain storage | Terminal masks | Target coefficient bits | Main queries | Mask queries | Achieved coefficient bits | Maximum complete bytes | Expected bytes |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| Current | Full reveal | 102 | 54, 27, 18, 14 | 16 | 102.1192 | 155,816 | 150,816.18 |
| Current | Full reveal | 104.7807 | 57, 29, 20, 15 | 17 | 104.7922 | 164,360 | 159,017.41 |
| Current | Lane compression | 102 | 53, 27, 18, 14 | 17 | 102.2296 | 151,544 | 146,530.09 |
| Current | Lane compression | 104.7807 | 57, 28, 20, 15 | 18 | 104.7966 | 160,120 | 154,755.36 |
| Twice current | Full reveal | 102 | 40, 23, 17, 13 | 17 | 102.0491 | 142,824 | 138,380.39 |
| Twice current | Lane compression | 102 | 40, 23, 17, 13 | 17 | 102.0308 | 138,248 | 133,804.16 |

The current main row counts are `(2^23,2^22,2^21,2^20)`. Doubling them means
`(2^24,2^23,2^22,2^21)`, which doubles encoded main storage while leaving the
message and mask domain unchanged. This uses the existing uniform log-blowup
configuration. No nonuniform-domain implementation change is assumed.

The screen found no doubled-domain profile at the 104.7807-bit target in its
query/agreement range. This is not an impossibility result: more queries also
increase occupied degree through their seed budget and can alter the MCA bound.
The smallest screened row is still above 128 KiB. Increasing grinding alone
is a limited remedy because the AES inverse-query term remains at budget 2^100.

The 104.7807-bit comparison targets frozen v2. The newer uncompressed
public-second capacity profile has a slightly higher coefficient, 104.8876.
A separate one-query neighbor check reaches that target with
`(58,29,20,15)` main queries and 17 mask queries: 165,272 bytes maximum and
105.0219 coefficient bits. This check is recorded separately; it was not
another full optimization.

## Complete geometry of the recommended comparison

For the 164,360-byte row, the source encoding seeds are `(59,31,22,17)`:
each source has its own query count plus two. Occupied main degrees are
`(1,048,635,65,567,4,118,273)`. The dynamic mask messages have lengths
`(61,33,24)`, each preceding source-query count plus four. The static mask
message remains 276 coordinates, or 69 per lane. With 19 encoding seeds per
mask lane, the mask degrees are `(88,80,52,43)`, with the first repeated four
times.

| Stage | Rows | Strict degree | Agreement | Joint list bound |
| --- | ---: | ---: | ---: | ---: |
| Initial main | 8,388,608 | 1,048,635 | 0.3857052747570237 | 10.97144 |
| Main 1 | 4,194,304 | 65,567 | 0.14586670811554975 | 23.07194 |
| Main 2 | 2,097,152 | 4,118 | 0.059076426286651086 | 37.41646 |
| Main 3 | 1,048,576 | 273 | 0.021474508466780125 | 105.64743 |
| Joint masks | 65,536 | 88 maximum | 0.04050609434978603 | 131.43366 |

The source terminal reveal is 256 message elements plus 17 seed elements.
The full mask reveal contains 527 field elements. The binary authentication
bound charges all four mask roots separately despite their shared row tuple.
The compact codec still omits reconstructible fresh values and retains all
existing empty slots and vector framing.

| Complete-submission component | Maximum bytes |
| --- | ---: |
| Main authentication, including initial three-source values | 111,424 |
| Mask authentication and carried values | 27,760 |
| Main terminal message and seeds | 4,368 |
| Mask terminal coefficients | 8,432 |
| All other payload, framing, outer proof and submission envelope | 12,376 |
| Total | 164,360 |

Main authentication dominates the increase. Initial source queries rise from
27 to 57, and each authenticated initial row contains 48 base-field elements
before its Merkle siblings.

## Security and search accounting

For every main code use `rho=d/n` and

    L = (a-rho)/(a^2-rho),  a > sqrt(rho).

This is a joint vector list on one common agreement set. Its bound is
independent of width: initial source batching, intermediate folds, and the
terminal main pair use the same stage list. Scalar affine MCA uses the
explicit [BCHKS25 Theorem 4.6](https://eprint.iacr.org/2025/2055) expression
at reduced rate `(d-1)/n`. Each fold with v parent lanes charges
`(v/2)*beta + 3*L*M/Q`; the old capacity-specific v/16 factor is removed.
The initial source batch still charges 32 scalar MCA calls. Masks retain their
joint Johnson list and lane-wise Johnson MCA errors.

The full event ledger includes the outer identities and both sumchecks,
private batching, all PCS epsilons and scalar folds, OOD tuples, source and
mask queries, constraint batching, gamma, indexed-hash privacy, binding, and
the AES key-collision allowance. Every event retains its actual ticket prefix.
Mask queries share the final source-query ticket. Public second-sumcheck
epsilon and round errors remain charged without a mask-list factor.

OOD accounting excludes the union of current, naturally folded, and next
domains, plus zero and the prior OOD point. The numerator retains the larger
inherited concatenated-degree upper bound; using the exact OOD degree could
only reduce that already negligible contribution. Both OOD points precede
either answer.

The search minimizes each main stage's dominant scalar-MCA/query terms over
a finite agreement grid, screens thirteen query counts from its first viable
count, and tests mask query counts 12 through 32. Mask agreement grids include
the BCHKS multiplicity boundaries for each physical mask degree. Every accepted
candidate is checked against the complete ledger. This restriction, and the
finite grid, prevent a global optimality claim. JSON retains all selected
agreements, events, component sizes, and query-feedback geometry.

## Validation and next step

The independent wire formula matches the full component model, including the
public envelope and all query-dependent seed lengths. The rational fallback
also reproduces a separately computed 165,240-byte bound and 103.0626292-bit
coefficient. Five Python tests compare the detailed ledger with a separate
aggregate expression and check that fold list terms are independent of width.
An 80-digit Decimal check confirms the multiplicity ceilings and positive
Johnson slack for every selected profile using each serialized float exactly.
These are accounting tests, not a proof run or security certification.

Three independent tests using the actual parameter constructors and codec
confirm complete-submission bounds of 165,240, 164,360, and 155,816 bytes for
the rational, comparable-margin, and target-102 geometries respectively.
Their [validation record](results/johnson-codec-implementation/README.md) and
[manifest](results/johnson-codec-implementation/manifest.json) retain the
component checks. These use synthetic authentication shapes, not emitted
cryptographic proofs.

Artifacts: [model](tools/small_wrapper_johnson.py),
[tests](tools/test_small_wrapper_johnson.py),
[selected profiles](results/small-wrapper-johnson/johnson.json), and
[current-margin neighbor](results/small-wrapper-johnson/current-margin-extra-query.json).
The existing production profile and its calibration status remain unchanged.
Next, register a named Johnson profile, then run and verify a full proof.
If 128 KiB is a hard requirement, explore the fold schedule and communication
structure; the fixed-storage screen does not reach it, and extra grinding
alone cannot remove the AES inverse-query floor.
