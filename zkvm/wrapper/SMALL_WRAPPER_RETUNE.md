# Mask communication retuning after the v2 baseline

The strongest low-risk size improvement is to remove the private masks from
the public second MulPerm sumcheck. At unchanged parameters this saves 7,168
bytes. With eighteen common mask queries and the same 65,536-row domain, the
complete-submission maximum becomes 108,584 bytes. A further transparent
compression of the already public blinded mask vector lowers it to 104,520
bytes. Neither proposal changes the frozen v2 files or its 128-KiB bound.

`tools/small_wrapper_retune.py` searches static widths 1,2,4,8,16,32, domain
logs 12–22, and query counts 8–40. It screens 13,068 geometric choices using a
finite agreement grid. This is a reproducible search, not a global optimum
claim. `results/small-wrapper-retune/retune.json` contains selected full event
ledgers and exact proposed wire accounting. No codewords or proofs are built.

## Compared profiles

All rows retain the main-code parameters and use uniform 30-bit tickets.
The coefficient column includes the AES inverse-query allowance at budget 2^100,
the complete outer/PCS event sum, privacy, and binding reserve.

| Candidate | Maximum complete bytes | Expected bytes | Coefficient bits |
| --- | ---: | ---: | ---: |
| Frozen v2 | 118,760 | 115,136.59 | 104.7807 |
| Public second sumcheck; original mask geometry | 111,592 | 107,968.59 | 105.1418 |
| Public second; W = 4, n=65,536, q = 18 | 108,584 | 105,109.00 | 104.8876 |
| Public second and terminal compression; W = 4, n=65,536, q = 18 | 104,520 | 101,044.74 | 104.8800 |
| Public second and terminal compression; W = 8, n=524,288, q = 12 | 100,528 | 97,741.37 | 102.7519 |

The q = 18 uncompressed row uses the best grid agreement near 0.04615082.
The recommended compressed row uses the simple exact agreement 3/64; its
Johnson list bound is 2983/55. The last row deliberately accepts a smaller
coefficient margin and increases mask domain size eightfold. W = 8 also adds
four additional static lanes. It is a smaller wire target with greater
encoding/storage cost, not the default recommendation.

## What the search changes

Static packing rounds the private pool up to its physical width before the
four 16-field PCS mask blocks. With pool 211 and width 4, this is 212+64=276
coordinates, or 69 per lane. Seed counts remain q+2 for every physical lane.
Dynamic message lengths remain 31,17,13, since main query counts are unchanged.

All four roots remain paired and use one domain and one query tuple. The
Johnson list bound uses the maximum occupied degree. Uncompressed candidates
charge each lane's actual affine-MCA error. Compressed candidates enlarge
every mask candidate code to the common maximum degree and charge that
common-degree error for gamma and each new transparent scalar fold.

Widths 1 and 2 require generalizing the static layout's current width-at-least 4
guard. Their coefficient projection is still linear, but the implementation
currently rejects that configuration. Width 32 requires a new indexed hash
payload path: its paired leaf exceeds the current 960-byte payload limit.
The recommended width 4 candidate requires neither change.

The public second-sumcheck model retains the existing epsilon, sends its zero
auxiliary, and uses zero mask coefficients. Its error is 421/|F|, replacing
421*M/|F|. It keeps the identically zero second anchor in the five-claim layout.
Removing the epsilon or auxiliary bytes is not credited here.

## Why further root merging is not a free saving

The three dynamic mask messages depend on earlier source-fold challenges.
They cannot be incorporated into the early static root. A final root over all
four existing trees does not authenticate their contents to their earlier
roots for free. A binary tree over four subtree roots only shares the top
two levels; the four independent row paths still need their existing siblings.
The current retuning keeps those paths and prices each one explicitly.

Terminal compression instead reduces the coefficient reveal. It introduces
three transparent lane rounds and retains all authentication paths. Its full
protocol and conditional extraction argument are in
`TERMINAL_MASK_COMPRESSION.md`. This is the substantive next construction to
review after the public-second change.

## A smaller representation of additive masks

An additive mask on k variables has the form

    U(X) = sum_j sigma_j(X_j)
         = kappa + sum_j sum_{h=1}^d b_{j,h} X_j^h,

where kappa is the sum of the k individual constant coefficients. Sampling
one constant and all kd nonconstant coefficients gives exactly the same
distribution on U as sampling k complete degree-d polynomials. The kernel of
the old-to-new map consists precisely of constant shifts whose sum is zero.
Every sumcheck partial sum depends on U, so those redundant constants do not
change a wire or terminal aggregate.

For the first outer sumcheck this changes 26*8=208 private fields to
26*7+1=183. Including three witness-mask values gives a pool of 186.
Each four-round cubic PCS mask needs 4*3+1=13 fields, giving 52 future fields.
With width 4, the static message has ceil(186/4)*4+52=240 coordinates, or
60 per lane. Its logical projection must explicitly insert zero constants
in the omitted positions; the current layout does not implement that map.

At the recommended n=65,536, q=18, a=3/64, this changes the common degree to
D=80 and the Johnson list bound to 46.75. Before lane compression it saves
576 bytes. After lane compression it saves 144 bytes, giving a complete
maximum of **104,376 bytes**, expected 100,900.74 bytes, and coefficient
104.93497679 bits. The JSON records this alternative separately and marks
the second sumcheck's public status explicitly; it does not infer that status
from the private-pool length.

This representation needs a new physical-to-logical projection and an online
mask-distribution audit. It does not change sumcheck wire degrees or source
query counts. It is a small follow-on to the main proposal, not a prerequisite.

## Validation and recommendation

Five local Python tests reproduce the frozen event coefficient and full wire
bound, compare the aggregated screen with every detailed event, verify dense
covector lane-sumcheck algebra, and charge the new fresh values and nonces.
They are accounting checks, not security proofs or benchmarks.

Start with the public-second change, then review and implement the width 4,
q = 18 terminal-compression profile. It lowers the deterministic complete bound
by 14,240 bytes while retaining slightly more modeled coefficient margin than
v2. Keep the wider-domain 98.17-KiB alternative as a separate future size target.
