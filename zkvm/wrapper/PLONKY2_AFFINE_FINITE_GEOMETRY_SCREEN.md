# Terminal size on the finite-profile recursive geometry

Both finite-profile geometry runs put the terminal at 32,768 rows with 18,555 gates before build. The runs use the same synthetic 68-word interface with deterministic surrogate child keys. They exercise the builder without committing the fixed-column LDE or producing proofs. In the source-sized run, the leaf has 524,288 rows. The subsequent padded row counts agree across both runs. An actual-key rebuild must confirm the terminal shape before registration. [Geometry fingerprints and calculations](results/plonky2-affine-finite-geometry-screen.json)

| Stage | Small leaf run rows | Source-sized leaf run rows |
| --- | ---: | ---: |
| Blinded leaf | 16,384 | 524,288 |
| Standard 1 | 16,384 | 16,384 |
| Standard 2 | 16,384 | 16,384 |
| Standard 3 | 16,384 | 16,384 |
| High rate | 16,384 | 16,384 |
| Terminal | 32,768 | 32,768 |

## Compact parameters on the larger terminal

The terminal has 56 fixed columns and 221 logical extension openings. The derived-fixed codec transmits 165 of those openings. The three private row widths are 139, 14, and 24 field elements with salts. The preinstalled coefficient section occupies 14,680,064 bytes at this shape.

At rate bits 11, nine queries, and folds \([4,3]\), the strict degrees are \([32832,2056,260]\). Applying the native codec's shared-frontier maximum gives **46,027 bytes** of payload or **46,296 bytes** with the 269-byte modeled envelope. The figure exceeds 40,000 bytes by 6,296. It excludes delivery of the fixed coefficient section. [Native byte breakdown](results/plonky2-affine-finite-geometry-screen.json)

The earlier numerical capacity premise used agreement \(0.006\), list cap 256, work bits 36, and a per-level allowance \(2^{20}/Q\), where \(Q\) is the quadratic extension order. On this larger shape the permutation term alone is about \(2^{-98.791}\). The algebra and query-trial terms sum to \(2^{-98.515}\) before adding any proximity allowance. With the proposed 17-level allowance, the total is about \(2^{-98.481}\). The old constants exceed the \(2^{-100}\) terminal coefficient target even under their proposed hypotheses. [Earlier capacity screen](PLONKY2_AFFINE_CAPACITY_CANDIDATE.md)

## Finite-bound alternatives

The screen evaluates the published finite affine bounds above the Johnson threshold. It considers rate bits 8 through 14, at most 15 queries, and work settings 24, 32, 36, and 40. The fold schedules have two to four folds, one to six bits per fold, and seven to eleven fold bits in total. For each shape and work/query pair, the preliminary grid retains one agreement threshold for exact validation. Candidate ordering and byte accounting use the native codec. The cheapest validated row at each rate and work setting is recorded in the results. [Search code](tools/plonky2_affine_geometry_screen.py) · [Finite screen](tools/plonky2_terminal_affine_screen.py)

| Selection | Rate bits | Queries | Work bits | Folds | Payload bytes | With modeled envelope | Terminal coefficient bits | Dense wires GiB |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| Cheapest validated row | 13 | 11 | 40 | \([4,4]\) | 56,114 | 56,383 | 100.098 | 270 |
| Cheapest at rate bits at most 12 | 12 | 12 | 40 | \([4,4]\) | 59,085 | 59,354 | 100.487 | 135 |

The cheapest row uses strict degrees \([32960,2064,133]\) and a list bound of 77. Both rows have \(2^{40}\) expected work trials in the unbounded honest search. Dense wire storage excludes other commitments, Merkle nodes, layout copies, and FFT scratch. The grid found no validated row at or below 40,000 bytes. The reported coefficients precede adaptive query budgets, binding, and recursive composition. They do not establish an application fit or a whole-chain security level.
