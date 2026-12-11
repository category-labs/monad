# Seven-bit MulPerm kernel experiment

The follow-up [sparse contraction experiment](SPARSE_CONTRACTION.md) uses the
actual permutation and reduces this round further by exploiting fixed points
and sharing partial polynomial sums. The timings below retain the original
synthetic benchmark for comparison.

This experiment isolates the second group round identified in
[PROFILING.md](PROFILING.md). It compares coefficient convolution, evaluation
accumulation, grouped evaluation accumulation, and AVX-512 evaluation
accumulation against the existing portable round implementation.

**AVX-512 evaluation is the measured winner: 17.05 seconds including pattern
extraction and preparation, versus 210.53 seconds for the portable round.**
That is a 12.35x improvement on the full-size synthetic fixture.

Two sequential samples over 2^26 cells on one pinned Ryzen 9 7950X core gave:

| Kernel | Mean kernel seconds | Including extraction and preparation |
|---|---:|---:|
| Existing portable round | 210.53 | 210.53 |
| Coefficient convolution | 110.60 | 111.62 |
| Evaluation accumulation | 97.50 | 98.52 |
| Grouped evaluation accumulation | 74.55 | 75.58 |
| AVX-512 evaluation accumulation | 16.03 | 17.05 |

The AVX-512 calls took 16.0264 and 16.0273 seconds. Pattern extraction took
1.0620 and 0.9785 seconds. Every sample matched all coefficients. Three
reduced samples at 2^20 cells also matched; their median AVX-512 kernel
time was 0.2504 seconds. The three focused release tests passed on Windows
and Linux, and the Linux default library build check passed. The full-size
benchmark used approximately 14.25 GiB peak RSS. No end-to-end proving
speedup is established by these kernel measurements.

The candidates are compiled only for tests or `bench-internals`. They do not
change production dispatch, proof parameters, masking, or transcript encoding.
The implementation lives in Hypercat's
`hypercat/src/ml_plonk/hyper/mulperm/seven_bit*.rs` files. The executable is
`hypercat/examples/mulperm_seven_bit.rs`.

## Kernel contract

All arithmetic is over the existing Goldilocks quadratic extension
\(F=\mathbb F_p[u]/(u^2-7)\). After binding the first group challenge, each
cell supplies seven four-bit patterns. A pattern selects one precomputed
quadratic \(Q_{b,k}\in F[T]\) for bit position \(b\).
For cell weights \(e_x\in F\), the kernels return every coefficient of

\[
A(T)=\sum_x e_x\prod_{b=0}^{6}Q_{b,k_b(x)}(T),\qquad \deg A\leq14.
\]

The source groups have widths `[7,7,6,6]`. Nibble bit `g` stores source
group `g`'s bit. The missing seventh bits of groups 2 and 3 are zero.
After the first challenge, the folded low side pairs groups 0 and 2;
the folded high side pairs groups 1 and 3.

The common group equality factor is \(G(T)=g_0+g_1T\). The fixture applies
it once after accumulation and compares the existing compressed message:

\[
m_0=g_0A_0,\qquad
m_{j-1}=g_0A_j+g_1A_{j-1}\ (2\leq j\leq14),\qquad
m_{14}=g_1A_{14}.
\]

The aggregate coefficient \(A_1\) is retained because it contributes to
\(m_1\). Only the final message omits the linear coefficient.

## Candidate organization

- Coefficient form precomputes products of 3, 2, and 2 factors. Each cell
  joins those products and accumulates the weighted coefficients.
- Evaluation form precomputes each factor at the 15 base-field points
  `0..14`. Each cell accumulates weighted point products. A single Newton
  interpolation recovers the aggregate coefficients after the scan.
- Grouped evaluation form precomputes three pairs of factors. Each cell
  joins those pairs and the seventh factor at each point.
- AVX-512 evaluation form packs points `0..7` and `8..14` into two vectors
  per extension coordinate. The unused sixteenth lane is zero. It uses
  Hypercat's existing Goldilocks vector arithmetic and keeps accumulators
  packed until interpolation. Runtime feature detection guards entry.

The hot loops use fixed-size storage and allocate no heap objects. Table
construction occurs before each measured kernel call. The SIMD factor
table occupies 28 KiB; its lanes represent evaluation points, not cells.

## Validation and measurement scope

Independent polynomial expansion checks the scalar candidates on arbitrary
extension-field factors. SIMD tests compare all coefficients with the scalar
candidate, including full-width field values. A separate fixture constructs
the existing `SecondSumcheckKernel`, binds the first challenge, and compares
every compressed coefficient with each candidate. Tests cover zero, one,
and non-base challenges, zero weights, empty inputs, padding, and partial
input lengths.

The performance fixture uses the bijection
`image(x) = 0x02ad5e95*x + 0x014baf31 (mod 2^26)` for source bits.
It generates equality weights from a fixed non-base point. This is a
synthetic input with the real `[7,7,6,6]` algebra, not an exported wrapper
permutation. Smaller runs use a prefix of the same 26-bit image sequence.
The affine permutation also moves padded slots; the production copy index
keeps padded slots fixed. Actual index locality remains to be measured.

The harness separately times raw scalar messages, pattern extraction,
preparation, and candidate accumulation. Each sample checks exact equality
before reporting success. Initial fixture generation is excluded from round
times. Reported inclusive candidate times include pattern extraction and
preparation; for SIMD this conservatively includes the unused scalar tables
constructed by the comparison harness.
Specifically, `preparation_s` includes factor derivation and all three
portable table sets. `simd_preparation_s` covers only SIMD table construction.

The [records](results/seven-bit-kernels/) preserve the source overlay,
checksums, host configuration, run script, raw samples, and summary.
Measurements run sequentially under the Phase 3 host lock, pinned to one
CPU on Peach. No complete wrapper proof is produced by this experiment.

Next, wire the winning kernel into the actual wrapper, measure extraction
or bounded tiling on its real bitplanes, and verify a fresh complete proof
with the accepted verifier.
