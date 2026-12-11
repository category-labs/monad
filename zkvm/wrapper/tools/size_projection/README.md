# Phase 1 Hypercat proof size projection

From the Monad repository root, run the projection with the sibling
`hypercat` checkout in place:

```sh
cargo run --locked --manifest-path zkvm/wrapper/tools/size_projection/Cargo.toml -j2
```

The utility calculates proof sizes from Hypercat's parameter and opening
projection APIs. It runs without allocating a witness or generating a
proof. The [recorded run](results.txt) used the local Hypercat working tree
at HEAD `75cf1cdbf640fc51c8947acfe895887140b14b47`. The SHA-256 of its
tracked binary diff against HEAD was
`f1cf301522f5abb171b2038e0fabaa0cbad2f162a48d93a9331dd859b3767b2f`.
See [source provenance](source-provenance.json) and [locked dependencies](Cargo.lock).

## Modeled circuit and parameter grid

The layout has active copy width 3, three committed witness columns,
compiled degree 3, and five committed fixed gate columns. The verifier key
contains the fixed roots. The PCS uses source groups `[3,3,2]`, one row
point, five private terminal claims, and five public fixed-column claims.
The outer sumcheck and mask counts follow Hypercat's balanced MulPerm
group policy for the tested row dimensions.

The grid uses the general private-linear reduction and one opening per
commitment. It searches the following geometry for each row-domain
logarithm `n` from 18 through 26.

| Parameter | Values |
|---|---|
| Fold arity and leaf width | 16 |
| Log initial inverse rate | 3 through the smaller of 8 and `32-n` |
| Log mask inverse rate | 7 through 11 |
| Final log dimension | `8+n%4` or `12+n%4` |
| Transparent target | 100 through 112 bits |
| Coefficients per later fold mask | 4 |
| Fold grinding | 12 bits |
| Query grinding | 16 bits |

The scalar main-code domain, main Reed–Solomon domain, and each mask-code
domain must fit Goldilocks' two-adicity of 32. The schedule starts with
coset shift 7 and uses the first valid vector of consecutive shifts drawn
from 2 upward. Each reported row is the smallest expected submission
found in this bounded grid.

## Accounting and security assumptions

The ledger uses the conditional full-rate agreement model. It combines
Hypercat's hiding PCS knowledge error with the modeled outer algebraic
terms and an assumed global 128-bit authentication term for 32-byte
BLAKE3 digests. That term is an idealized input. A concrete hash-query
analysis and noninteractive Fiat–Shamir analysis remain open.

The separate privacy filter combines the interactive PCS privacy term
and the Boolean mask-coordinate abort term under ideal primitives.
Candidates must meet 100 bits in both modeled ledgers. This arithmetic
uses quadratic challenge fields. The 128-bit target profile requires
separate work.

The expected byte total adds typed PCS bytes, 16 bytes per outer
extension element, a 40-byte analogue of the current outer codec prefix,
and 269 bytes for application framing and statement. It includes expected
deduplicated Merkle frontiers. A complete Goldilocks codec and worst-case
size bounds remain to be verified.
