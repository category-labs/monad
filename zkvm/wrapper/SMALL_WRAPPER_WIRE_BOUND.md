# Complete-submission size bound for indexed v2

The pinned compact geometry has a deterministic upper bound of **118,760
bytes (115.9765625 KiB)** for the complete public submission. This includes
the outer proof, PCS proof, 60-byte envelope, and 209-byte statement. It leaves
12,312 bytes below 128 KiB. This bound is stronger than an expected Merkle-path
cost; no favorable query collisions are needed.

The model is `tools/small_wrapper_wire_bound.py`; its generated table is
`results/small-wrapper-masks/wire-bound.json`. The bound requires the registered
geometry and current compact codec. It is not an emitted proof measurement.

## Binary multiproof bound

Let a complete binary tree have 2^h leaves, and open q distinct leaves. Let a_k
be the number of occupied nodes at depth k measured from the root. Then a_0=1,
a_h=q, and its authentication frontier has

    S = sum_{k=0}^{h-1}(2 a_k-a_{k+1})
      = 2-q+sum_{k=1}^{h-1} a_k
      <= 2-q+sum_{k=1}^{h-1} min(q,2^k).

Balanced placement attains the bound: spread the leaves across each level as
evenly as possible. Duplicate raw queries reduce the distinct count. In every
target tree q is below half the leaf count, where the displayed maximum is
nondecreasing in q. Thus using the raw query count gives a valid upper bound.

The backend's internal node compressor has exactly two children. Input batch64
does not make it a 64-ary tree. Main leaves hold one complete arity16 WHIR row;
the terminal fresh-main tree has scalar leaves. Each paired mask tree contains
original and fresh lanes but only original values are transmitted. The compact
decoder reconstructs fresh values from the revealed blinded polynomial.

| Tree | Height | Queries | Max siblings | Serialized value bytes/leaf | Max bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial source (three base polynomials) | 23 | 27 | 491 | 384 | 26,080 |
| Destination source 1 | 22 | 13 | 237 | 256 | 10,912 |
| Destination source 2 | 21 | 9 | 160 | 256 | 7,424 |
| Terminal source | 20 | 8 | 136 | 256 | 6,400 |
| Terminal fresh main | 20 | 8 | 136 | 0 | 4,352 |
| Static paired masks | 16 | 20 | 232 | 64 | 8,704 |
| Each of three dynamic paired masks | 16 | 20 | 232 | 16 | 7,744 |
| Authentication total | | | | | 87,104 |

## Every fixed byte

The current codec keeps five sumcheck roots and auxiliary targets, even though
static roots repeat. It keeps eight logical mask-vector slots, including empty
aliases. The model does not credit an unimplemented root or framing elimination.

The PCS fixed payload is 20,856 bytes. It contains 768 sumcheck wire bytes,
15,024 mask-reveal bytes, 4,096 main-message bytes, 160 main-seed bytes, all roots
and claims, and all 29 PCS nonce slots. Its fixed counts and flags occupy 2,642
bits. Six final zero-padding bits make the framing 331 bytes. Query collisions
change vector lengths but not the fixed-width length fields.

The outer prefix is 10,200 bytes: magic4, indexed grouped commitment68,
28 ticket nonces (224), masked MulPerm fields (9,856), and three witness values (48).
The direct-selector path has no serialized public-gate values. The complete
submission adds exactly 269 bytes: header60 plus statement209.

| Object | Expected bytes | Deterministic maximum |
| --- | ---: | ---: |
| Compact PCS | 104,667.5861 | 108,291 |
| Compact complete proof | 114,867.5861 | 118,491 |
| Complete submission | 115,136.5861 | 118,760 |

The previous 116,160.5861-byte projection was conservative by exactly 1,024
bytes: it retained one obsolete 32-byte fresh-mask root and reserved 992 bytes
for codec changes. The submission's 269 bytes were already included in its
inherited non-PCS cost. They are not paid from that reserve.

Exhaustive tests check every leaf subset through height4 against the frontier
formula. Additional tests check sparse-query monotonicity and all fixed totals.
The adapter's executable full-geometry test confirms 20,856 fixed PCS payload
bytes and 21,187 canonical empty-opening bytes, hence 331 framing bytes.
The compact codec rejects an unpopulated fresh opening until omission metadata
exists; it uses the same count and tag fields as the canonical codec.
The shape-test log is `results/small-wrapper-masks/adapter-v2-geometry.log`.
