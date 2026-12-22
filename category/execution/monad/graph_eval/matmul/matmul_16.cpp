// Copyright (C) 2026 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

// u (m x k) times the transpose of v (n x k), both int16 or both uint16, into
// 16-bit outputs (matmul_narrow: 32-bit sums, shifts up to 16) or 64-bit
// outputs (matmul_wide: exact sums, any shift). Both kernels multiply with
// vpdpwssd, which multiplies signed words and adds each pair of products into
// a 32-bit lane.
//
// matmul_narrow: matmul_8.cpp's structure. 4x4 dot-product blocks over groups
// of 4 rows of v, the rows left over as one group; rows of u 4 at a time,
// then one at a time; the shift at run time; full 32-element steps, then one
// masked step of 1 to 32 elements. int16 needs no flip and no bias. uint16
// flips both operands (x ^ 0x8000 = x - 2^15, masked so that the lanes past
// the end stay 0), so
//     sum(u * v) = sum(u' * v') + 2^15 * (sum(u') + sum(v')) + k * 2^30,
// a bias per row of v (find_bias, or the first 1-row block when m < 4, as in
// matmul_8) and one per row of u, summed in each block's loop. 32-bit
// wrapping sums are exact for 16-bit outputs with shifts up to 16.
//
// matmul_wide: headroom from a byte split instead of widening every step.
// Each row of v is split into bytes, v = 256 * vh + vl with vl = v & 255
// (0..255) and vh = v >> 8 (arithmetic for int16: -128..127; logical for
// uint16: 0..255), each held in a word, and the sums with u are two vpdpwssd
// streams into 32-bit accumulators: hi = sum(u * vh) and lo = sum(u * vl).
// Their pair sums are below 2^24 in magnitude, so the streams run up to 128
// steps (see flush_steps) before they are flushed into 64-bit sums
// (256 * hi + lo, sign-extended). uint16 flips only u (u' = u ^ 0x8000 =
// u - 2^15) and splits v unflipped (both bytes 0..255), so
//     sum(u * v) = sum(u' * v) + 2^15 * sum(v),
// one bias per row of v (find_vsum, or the first 1-row block when m < 4) and
// none per row of u. 4x2 blocks (4 rows of u by 2 rows of v): each split row
// of v is used with 4 rows of u, 16 32-bit accumulators. Rows of v 2 at a
// time, the odd one left over as a group of 1; rows of u 4 at a time, the
// rest one at a time. Steps of 32 elements, the last 1 to 32 elements in one
// masked step.

#include <category/core/assert.h>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/matmul/matmul_16.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/types.hpp>

#include <immintrin.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN
enum class Signedness
{
    Signed,
    Unsigned
};

// A loop over a row of k >= 1 elements takes full 32-element (64-byte)
// vectors below full_iteration_end(k), the largest multiple of 32 below k,
// then one masked load of the last 1 to 32 elements, with
// iteration_tail_mask(k)
[[gnu::always_inline]] inline size_t full_iteration_end(size_t const k)
{
    return (k - 1) & ~size_t{31};
}

[[gnu::always_inline]] inline __mmask32 iteration_tail_mask(size_t const k)
{
    // _bzhi_u32 reads only the low 8 bits of its index; here it's 1 to 32
    return _bzhi_u32(
        ~uint32_t{0}, static_cast<unsigned>(k - full_iteration_end(k)));
}

// 16-bit outputs

// The 32 elements at p (those selected by mask; the rest are 0) as signed
// words: uint16 elements flipped to x - 2^15, the lanes outside the mask
// left 0
template <Signedness S>
[[gnu::always_inline]] inline __m512i
load(__mmask32 const mask, uint8_t const *const p)
{
    __m512i const x = _mm512_maskz_loadu_epi16(mask, p);
    if constexpr (S == Signedness::Signed) {
        return x;
    }
    else {
        __m512i const flip = _mm512_set1_epi16(static_cast<short>(0x8000));
        return _mm512_maskz_mov_epi16(mask, _mm512_xor_si512(x, flip));
    }
}

// Lane r of the result is the sum of the 16 lanes of a_r
[[gnu::always_inline]] inline __m128i reduce4_epi32(
    __m512i const a0, __m512i const a1, __m512i const a2, __m512i const a3)
{
    // In each 128-bit block: partial sums of a0, a1, a0, a1
    __m512i const t01 = _mm512_add_epi32(
        _mm512_unpacklo_epi32(a0, a1), _mm512_unpackhi_epi32(a0, a1));
    // In each 128-bit block: partial sums of a2, a3, a2, a3
    __m512i const t23 = _mm512_add_epi32(
        _mm512_unpacklo_epi32(a2, a3), _mm512_unpackhi_epi32(a2, a3));
    // In each 128-bit block: that block's sums of a0, a1, a2, a3
    __m512i const t = _mm512_add_epi32(
        _mm512_unpacklo_epi64(t01, t23), _mm512_unpackhi_epi64(t01, t23));
    // Add the four 128-bit blocks
    __m256i const h = _mm256_add_epi32(
        _mm512_castsi512_si256(t), _mm512_extracti64x4_epi64(t, 1));
    return _mm_add_epi32(
        _mm256_castsi256_si128(h), _mm256_extracti128_si256(h, 1));
}

// Shifts R results and stores their low 16 bits. Shift counts above 31 give
// all sign bits (sra) or 0 (srl), which is the right result for any shift.
template <Signedness S, size_t R>
[[gnu::always_inline]] inline void
store_narrow(__m128i x, uint8_t const shift, uint8_t *const out)
{
    __m128i const count = _mm_cvtsi32_si128(shift);
    if constexpr (S == Signedness::Signed) {
        x = _mm_sra_epi32(x, count);
    }
    else {
        x = _mm_srl_epi32(x, count);
    }
    if constexpr (R == 4) {
        _mm_storeu_si64(out, _mm_cvtepi32_epi16(x));
    }
    else {
        static_assert(R == 1);
        uint16_t const low = static_cast<uint16_t>(_mm_cvtsi128_si32(x));
        std::memcpy(out, &low, 2);
    }
}

// uint16 only: a vector whose lanes add up to 2^15 * sum(v') + k * 2^30
// (mod 2^32), from the vector s whose lanes add up to sum(v')
[[gnu::always_inline]] inline __m512i v_bias(__m512i const s, size_t const k)
{
    uint32_t const constant = static_cast<uint32_t>(k) << 30;
    return _mm512_add_epi32(
        _mm512_slli_epi32(s, 15),
        _mm512_zextsi128_si512(_mm_cvtsi32_si128(static_cast<int>(constant))));
}

// The R x C block of sums of the R (1 or 4) rows of u at xs with the C (1 to
// 4) rows of v at ys, all k elements long: the lanes of acc[r][c] add up to
// the sum of row r with row c (mod 2^32). For uint16, the accumulators start
// at vbias[c] (the bias of row c of v) and the block adds the bias of each
// of its rows of u, summed in the same loop; with Find_bias, vbias is found
// in the same loop too and stored for the later calls.
template <Signedness S, size_t R, size_t C, bool Find_bias>
[[gnu::always_inline]] inline void dot_block_narrow(
    uint8_t const *const xs, uint8_t const *const ys, size_t const k,
    __m512i (&vbias)[C], __m512i (&acc)[R][C])
{
    static_assert(R == 1 || R == 4);
    static_assert(C >= 1 && C <= 4);
    constexpr bool unsigned_ = S == Signedness::Unsigned;
    size_t const row = 2 * k;
    __m512i const ones = _mm512_set1_epi16(1);
    // Every loop over the accumulators is unrolled: GCC keeps a loop's
    // accumulators in memory
    __m512i vsum[C];
    __m512i usum[R];
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        vsum[c] = _mm512_setzero_si512();
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            if constexpr (unsigned_ && !Find_bias) {
                acc[r][c] = vbias[c];
            }
            else {
                acc[r][c] = _mm512_setzero_si512();
            }
        }
    }
#pragma GCC unroll 4
    for (size_t r = 0; r < R; r++) {
        usum[r] = _mm512_setzero_si512();
    }
    auto const step =
        [&] [[gnu::always_inline]] (size_t const i, __mmask32 const mask) {
            // Each row of u is loaded once and used with each row of v
            __m512i xb[R];
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                xb[r] = load<S>(mask, xs + r * row + 2 * i);
                if constexpr (unsigned_) {
                    usum[r] = _mm512_dpwssd_epi32(usum[r], xb[r], ones);
                }
            }
#pragma GCC unroll 4
            for (size_t c = 0; c < C; c++) {
                __m512i const yb = load<S>(mask, ys + c * row + 2 * i);
                if constexpr (unsigned_ && Find_bias) {
                    vsum[c] = _mm512_dpwssd_epi32(vsum[c], yb, ones);
                }
#pragma GCC unroll 4
                for (size_t r = 0; r < R; r++) {
                    acc[r][c] = _mm512_dpwssd_epi32(acc[r][c], xb[r], yb);
                }
            }
        };
    size_t const end = full_iteration_end(k);
    for (size_t i = 0; i < end; i += 32) {
        step(i, ~__mmask32{0});
    }
    step(end, iteration_tail_mask(k));

    if constexpr (unsigned_) {
        if constexpr (Find_bias) {
#pragma GCC unroll 4
            for (size_t c = 0; c < C; c++) {
                vbias[c] = v_bias(vsum[c], k);
#pragma GCC unroll 4
                for (size_t r = 0; r < R; r++) {
                    acc[r][c] = _mm512_add_epi32(acc[r][c], vbias[c]);
                }
            }
        }
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            __m512i const ubias = _mm512_slli_epi32(usum[r], 15);
#pragma GCC unroll 4
            for (size_t c = 0; c < C; c++) {
                acc[r][c] = _mm512_add_epi32(acc[r][c], ubias);
            }
        }
    }
}

// uint16 only: the biases of the C rows of v at ys (k elements long), as
// dot_block_narrow finds them with Find_bias, in a loop of their own
template <size_t C>
[[gnu::always_inline]] inline void
find_bias(uint8_t const *const ys, size_t const k, __m512i (&vbias)[C])
{
    size_t const row = 2 * k;
    __m512i const ones = _mm512_set1_epi16(1);
    __m512i vsum[C];
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        vsum[c] = _mm512_setzero_si512();
    }
    auto const step =
        [&] [[gnu::always_inline]] (size_t const i, __mmask32 const mask) {
#pragma GCC unroll 4
            for (size_t c = 0; c < C; c++) {
                vsum[c] = _mm512_dpwssd_epi32(
                    vsum[c],
                    load<Signedness::Unsigned>(mask, ys + c * row + 2 * i),
                    ones);
            }
        };
    size_t const end = full_iteration_end(k);
    for (size_t i = 0; i < end; i += 32) {
        step(i, ~__mmask32{0});
    }
    step(end, iteration_tail_mask(k));

#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        vbias[c] = v_bias(vsum[c], k);
    }
}

// Reduces, shifts and stores dot_block_narrow's results at out, whose rows
// are n elements apart. With C == 4, each row of the block reduces to 4
// adjacent results; otherwise each column reduces to R results a row of out
// apart (adjacent when n == 1).
template <Signedness S, size_t R, size_t C>
[[gnu::always_inline]] inline void store_block_narrow(
    __m512i const (&acc)[R][C], uint8_t const shift, uint8_t *const out,
    size_t const n)
{
    if constexpr (C == 4) {
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            store_narrow<S, 4>(
                reduce4_epi32(acc[r][0], acc[r][1], acc[r][2], acc[r][3]),
                shift,
                out + 2 * r * n);
        }
    }
    else {
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            __m128i sums;
            if constexpr (R == 4) {
                sums =
                    reduce4_epi32(acc[0][c], acc[1][c], acc[2][c], acc[3][c]);
            }
            else {
                static_assert(R == 1);
                sums = _mm_cvtsi32_si128(_mm512_reduce_add_epi32(acc[0][c]));
            }
            if (C == 1 && n == 1) {
                // out is one column, so its R results are adjacent
                store_narrow<S, R>(sums, shift, out);
            }
            else {
                // store_narrow writes R adjacent results; these go a row of
                // out apart
                uint8_t column[2 * R];
                store_narrow<S, R>(sums, shift, column);
#pragma GCC unroll 4
                for (size_t r = 0; r < R; r++) {
                    std::memcpy(out + 2 * (r * n + c), column + 2 * r, 2);
                }
            }
        }
    }
}

// Columns j to j + C - 1 of out (out points at column j of row 0), from the
// C rows of v at ys: rows of u 4 at a time, and the rows left over one at a
// time. For uint16, with m >= 4 the biases of the rows of v come from
// find_bias; otherwise the first row also finds them.
template <Signedness S, size_t C>
void matmul_columns_narrow(
    uint8_t const *const x, size_t const m, size_t const k, size_t const n,
    uint8_t const *const ys, uint8_t const shift, uint8_t *const out)
{
    size_t const row = 2 * k;
    __m512i vbias[C];
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        vbias[c] = _mm512_setzero_si512();
    }
    size_t i = 0;
    if constexpr (S == Signedness::Unsigned) {
        if (m >= 4) {
            find_bias<C>(ys, k, vbias);
        }
        else {
            __m512i acc[1][C];
            dot_block_narrow<S, 1, C, true>(x, ys, k, vbias, acc);
            store_block_narrow<S, 1, C>(acc, shift, out, n);
            i = 1;
        }
    }
    for (; i + 4 <= m; i += 4) {
        __m512i acc[4][C];
        dot_block_narrow<S, 4, C, false>(x + i * row, ys, k, vbias, acc);
        store_block_narrow<S, 4, C>(acc, shift, out + 2 * i * n, n);
    }
    for (; i < m; i++) {
        __m512i acc[1][C];
        dot_block_narrow<S, 1, C, false>(x + i * row, ys, k, vbias, acc);
        store_block_narrow<S, 1, C>(acc, shift, out + 2 * i * n, n);
    }
}

// out[i][j] is the sum over p of u[i][p] * v[j][p], 16-bit: rows of v 4 at
// a time, and the rows left over (fewer than 4) as one group
template <Signedness S>
void matmul_narrow(
    Tensor const &u, Tensor const &v, Tensor &out, uint8_t const post_shift)
{
    size_t const m = u.type().shape().dimensions()[0];
    size_t const k = u.type().shape().dimensions()[1];
    size_t const n = v.type().shape().dimensions()[0];
    uint8_t const *const x = u.data();
    uint8_t const *const y = v.data();
    uint8_t *const o = out.data();
    size_t const row = 2 * k;

    size_t j = 0;
    for (; j + 4 <= n; j += 4) {
        matmul_columns_narrow<S, 4>(
            x, m, k, n, y + j * row, post_shift, o + 2 * j);
    }
    switch (n - j) {
    case 3:
        matmul_columns_narrow<S, 3>(
            x, m, k, n, y + j * row, post_shift, o + 2 * j);
        break;
    case 2:
        matmul_columns_narrow<S, 2>(
            x, m, k, n, y + j * row, post_shift, o + 2 * j);
        break;
    case 1:
        matmul_columns_narrow<S, 1>(
            x, m, k, n, y + j * row, post_shift, o + 2 * j);
        break;
    default:
        break;
    }
}

// 64-bit outputs

// The most steps the 32-bit streams take between flushes. In a step, each
// 32-bit lane of a stream adds two products of a word of u (int16, or
// flipped uint16: -2^15..2^15 - 1) with a byte of v in a word:
// - int16 hi (vh in -128..127): products in [-4194176, 2^22], pair sums in
//   [-8388352, 2^23];
// - int16 lo, uint16 hi and lo (bytes in 0..255): products in
//   [-2^15 * 255, (2^15 - 1) * 255], pair sums in [-16711680, 16711170].
// From 0, 128 steps stay within [-2139095040, 2139029760], inside the int32
// range [-2^31, 2^31 - 1]; 129 steps could reach -2155806720 < -2^31.
constexpr size_t flush_steps = 128;

// The 32 elements of a row of u at p (those selected by mask) as signed
// words: uint16 elements flipped to x - 2^15. The lanes outside the mask are
// 0, or -2^15 for uint16; they meet split lanes of v that are 0.
template <Signedness S>
[[gnu::always_inline]] inline __m512i
load_u(__mmask32 const mask, uint8_t const *const p)
{
    __m512i const x = _mm512_maskz_loadu_epi16(mask, p);
    if constexpr (S == Signedness::Signed) {
        return x;
    }
    else {
        return _mm512_xor_si512(
            x, _mm512_set1_epi16(static_cast<short>(0x8000)));
    }
}

// The high bytes of the words of y, as words: arithmetic shift for int16
// (-128..127), logical for uint16 (0..255)
template <Signedness S>
[[gnu::always_inline]] inline __m512i high_bytes(__m512i const y)
{
    if constexpr (S == Signedness::Signed) {
        return _mm512_srai_epi16(y, 8);
    }
    else {
        return _mm512_srli_epi16(y, 8);
    }
}

// uint16 only: the words y (the lanes outside mask 0) flipped to y - 2^15,
// the lanes outside mask left 0
[[gnu::always_inline]] inline __m512i
flip_masked(__mmask32 const mask, __m512i const y)
{
    return _mm512_maskz_mov_epi16(
        mask,
        _mm512_xor_si512(y, _mm512_set1_epi16(static_cast<short>(0x8000))));
}

// The 64-bit accumulator wide plus 256 * hi + lo, with the 32-bit lanes of
// hi and lo sign-extended
[[gnu::always_inline]] inline __m512i
flush_add(__m512i const wide, __m512i const hi, __m512i const lo)
{
    __m512i const h = _mm512_add_epi64(
        _mm512_cvtepi32_epi64(_mm512_castsi512_si256(hi)),
        _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(hi, 1)));
    __m512i const l = _mm512_add_epi64(
        _mm512_cvtepi32_epi64(_mm512_castsi512_si256(lo)),
        _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(lo, 1)));
    return _mm512_add_epi64(wide, _mm512_add_epi64(_mm512_slli_epi64(h, 8), l));
}

// Lanes r of the result: the sums of the 8 lanes of a_r
[[gnu::always_inline]] inline __m256i reduce4_epi64(
    __m512i const a0, __m512i const a1, __m512i const a2, __m512i const a3)
{
    // In each 128-bit block: partial sums of a0, a1 (and of a2, a3)
    __m512i const t01 = _mm512_add_epi64(
        _mm512_unpacklo_epi64(a0, a1), _mm512_unpackhi_epi64(a0, a1));
    __m512i const t23 = _mm512_add_epi64(
        _mm512_unpacklo_epi64(a2, a3), _mm512_unpackhi_epi64(a2, a3));
    // Add the two 256-bit halves: (a0, a1) and (a2, a3) in two 128-bit blocks
    __m256i const s01 = _mm256_add_epi64(
        _mm512_castsi512_si256(t01), _mm512_extracti64x4_epi64(t01, 1));
    __m256i const s23 = _mm256_add_epi64(
        _mm512_castsi512_si256(t23), _mm512_extracti64x4_epi64(t23, 1));
    // Add the 128-bit blocks: a0, a1, a2, a3
    return _mm256_add_epi64(
        _mm256_permute2x128_si256(s01, s23, 0x20),
        _mm256_permute2x128_si256(s01, s23, 0x31));
}

// The 64-bit results in x shifted (arithmetically for int16, logically for
// uint16). Shift counts above 63 give all sign bits (sra) or 0 (srl), which
// is the right result for any shift.
template <Signedness S>
[[gnu::always_inline]] inline __m256i
shift_sums(__m256i const x, uint8_t const shift)
{
    __m128i const count = _mm_cvtsi32_si128(shift);
    if constexpr (S == Signedness::Signed) {
        return _mm256_sra_epi64(x, count);
    }
    else {
        return _mm256_srl_epi64(x, count);
    }
}

// Shifts R 64-bit results (in the low lanes of x) and stores them
template <Signedness S, size_t R>
[[gnu::always_inline]] inline void
store_wide(__m256i const x, uint8_t const shift, uint8_t *const out)
{
    __m256i const y = shift_sums<S>(x, shift);
    if constexpr (R == 4) {
        _mm256_storeu_si256(reinterpret_cast<__m256i_u *>(out), y);
    }
    else if constexpr (R == 2) {
        _mm_storeu_si128(
            reinterpret_cast<__m128i_u *>(out), _mm256_castsi256_si128(y));
    }
    else {
        static_assert(R == 1);
        _mm_storeu_si64(out, _mm256_castsi256_si128(y));
    }
}

// The R x C block of sums of the R (1 or 4) rows of u at xs with the C (1 or
// 2) rows of v at ys, all k elements long: the 64-bit lanes of wide[r][c] add
// up to the sum of row r of u (flipped for uint16) with row c of v. For
// uint16 with Find_bias, vsum[c]'s 32-bit lanes add up to the sum of row c
// of v' (flipped).
template <Signedness S, size_t R, size_t C, bool Find_bias>
[[gnu::always_inline]] inline void dot_block_wide(
    uint8_t const *const xs, uint8_t const *const ys, size_t const k,
    __m512i (&wide)[R][C], __m512i (&vsum)[C])
{
    static_assert(R == 1 || R == 4);
    static_assert(C == 1 || C == 2);
    constexpr bool unsigned_ = S == Signedness::Unsigned;
    size_t const row = 2 * k;
    __m512i const ones = _mm512_set1_epi16(1);
    __m512i const low_byte = _mm512_set1_epi16(0xff);
    // The 32-bit streams: sums of u with the high and the low bytes of v
    __m512i hi[R][C];
    __m512i lo[R][C];
    // Every loop over the accumulators is unrolled: GCC keeps a loop's
    // accumulators in memory
#pragma GCC unroll 2
    for (size_t c = 0; c < C; c++) {
        vsum[c] = _mm512_setzero_si512();
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            wide[r][c] = _mm512_setzero_si512();
            hi[r][c] = _mm512_setzero_si512();
            lo[r][c] = _mm512_setzero_si512();
        }
    }
    auto const step = [&] [[gnu::always_inline]] (
                          size_t const i, __mmask32 const mask) {
        // Each row of u is loaded once and used with each row of v
        __m512i xb[R];
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            xb[r] = load_u<S>(mask, xs + r * row + 2 * i);
        }
#pragma GCC unroll 2
        for (size_t c = 0; c < C; c++) {
            // Lanes outside the mask: 0, so both bytes are 0
            __m512i const y =
                _mm512_maskz_loadu_epi16(mask, ys + c * row + 2 * i);
            if constexpr (unsigned_ && Find_bias) {
                vsum[c] =
                    _mm512_dpwssd_epi32(vsum[c], flip_masked(mask, y), ones);
            }
            __m512i const yh = high_bytes<S>(y);
            __m512i const yl = _mm512_and_si512(y, low_byte);
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                hi[r][c] = _mm512_dpwssd_epi32(hi[r][c], xb[r], yh);
                lo[r][c] = _mm512_dpwssd_epi32(lo[r][c], xb[r], yl);
            }
        }
    };
    auto const flush = [&] [[gnu::always_inline]] () {
#pragma GCC unroll 2
        for (size_t c = 0; c < C; c++) {
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                wide[r][c] = flush_add(wide[r][c], hi[r][c], lo[r][c]);
                hi[r][c] = _mm512_setzero_si512();
                lo[r][c] = _mm512_setzero_si512();
            }
        }
    };
    // Chunks of up to flush_steps - 1 full steps, each but the last followed
    // by a flush; the last chunk takes the masked last step too (up to
    // flush_steps steps), then the last flush. (With the masked step as the
    // last iteration of the loop, GCC copied every accumulator into another
    // register and back around each vpdpwssd, and spilled two of them.)
    size_t const end = full_iteration_end(k);
    size_t i = 0;
    for (;;) {
        size_t const chunk_end = std::min(end, i + 32 * (flush_steps - 1));
        for (; i < chunk_end; i += 32) {
            step(i, ~__mmask32{0});
        }
        if (i == end) {
            break;
        }
        flush();
    }
    step(end, iteration_tail_mask(k));
    flush();
}

// What every result of a row of v adds at the end: for uint16,
// 2^15 * sum(v) = 2^15 * sum(v') + k * 2^30 (vsum's lanes add up to
// sum(v')); for int16, 0
template <Signedness S>
[[gnu::always_inline]] inline int64_t v_term(__m512i const vsum, size_t const k)
{
    if constexpr (S == Signedness::Unsigned) {
        return (int64_t{_mm512_reduce_add_epi32(vsum)} << 15) +
               (static_cast<int64_t>(k) << 30);
    }
    else {
        return 0;
    }
}

// uint16 only: the sums of the C rows of v' at ys (k elements long), as
// dot_block_wide finds them with Find_bias, in a loop of their own
template <size_t C>
[[gnu::always_inline]] inline void
find_vsum(uint8_t const *const ys, size_t const k, __m512i (&vsum)[C])
{
    size_t const row = 2 * k;
    __m512i const ones = _mm512_set1_epi16(1);
#pragma GCC unroll 2
    for (size_t c = 0; c < C; c++) {
        vsum[c] = _mm512_setzero_si512();
    }
    auto const step = [&] [[gnu::always_inline]] (
                          size_t const i, __mmask32 const mask) {
#pragma GCC unroll 2
        for (size_t c = 0; c < C; c++) {
            vsum[c] = _mm512_dpwssd_epi32(
                vsum[c],
                flip_masked(
                    mask, _mm512_maskz_loadu_epi16(mask, ys + c * row + 2 * i)),
                ones);
        }
    };
    size_t const end = full_iteration_end(k);
    for (size_t i = 0; i < end; i += 32) {
        step(i, ~__mmask32{0});
    }
    step(end, iteration_tail_mask(k));
}

// Reduces dot_block_wide's results, adds the terms of their rows of v
// (v_terms), shifts and stores them at out, whose rows are n elements apart.
// With C == 2, each row of the block gives 2 adjacent results (two rows per
// reduce4_epi64 when R == 4); with C == 1, the column reduces to R results a
// row of out apart (adjacent when n == 1).
template <Signedness S, size_t R, size_t C>
[[gnu::always_inline]] inline void store_block_wide(
    __m512i const (&wide)[R][C], int64_t const (&v_terms)[2],
    uint8_t const shift, uint8_t *const out, size_t const n)
{
    static_assert(C == 1 || C == 2);
    if constexpr (C == 2 && R == 4) {
        __m256i const vt =
            _mm256_setr_epi64x(v_terms[0], v_terms[1], v_terms[0], v_terms[1]);
#pragma GCC unroll 2
        for (size_t r = 0; r < R; r += 2) {
            // Lanes: row r with rows 0 and 1 of v, then row r + 1 with them
            __m256i const sums = shift_sums<S>(
                _mm256_add_epi64(
                    reduce4_epi64(
                        wide[r][0], wide[r][1], wide[r + 1][0], wide[r + 1][1]),
                    vt),
                shift);
            _mm_storeu_si128(
                reinterpret_cast<__m128i_u *>(out + 8 * r * n),
                _mm256_castsi256_si128(sums));
            _mm_storeu_si128(
                reinterpret_cast<__m128i_u *>(out + 8 * (r + 1) * n),
                _mm256_extracti128_si256(sums, 1));
        }
    }
    else if constexpr (C == 2) {
        static_assert(R == 1);
        __m256i const sums = _mm256_setr_epi64x(
            _mm512_reduce_add_epi64(wide[0][0]) + v_terms[0],
            _mm512_reduce_add_epi64(wide[0][1]) + v_terms[1],
            0,
            0);
        store_wide<S, 2>(sums, shift, out);
    }
    else {
        __m256i sums;
        if constexpr (R == 4) {
            sums = _mm256_add_epi64(
                reduce4_epi64(wide[0][0], wide[1][0], wide[2][0], wide[3][0]),
                _mm256_set1_epi64x(v_terms[0]));
        }
        else {
            static_assert(R == 1);
            sums = _mm256_set1_epi64x(
                _mm512_reduce_add_epi64(wide[0][0]) + v_terms[0]);
        }
        if (n == 1) {
            // out is one column, so its R results are adjacent
            store_wide<S, R>(sums, shift, out);
        }
        else {
            // store_wide writes R adjacent results; these go a row of out
            // apart
            uint8_t column[8 * R];
            store_wide<S, R>(sums, shift, column);
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                std::memcpy(out + 8 * r * n, column + 8 * r, 8);
            }
        }
    }
}

// Columns j to j + C - 1 of out (out points at column j of row 0), from the
// C rows of v at ys: rows of u 4 at a time, and the rows left over one at a
// time. For uint16, with m >= 4 the sums of the rows of v come from
// find_vsum; otherwise the first row also finds them.
template <Signedness S, size_t C>
void matmul_columns_wide(
    uint8_t const *const x, size_t const m, size_t const k, size_t const n,
    uint8_t const *const ys, uint8_t const shift, uint8_t *const out)
{
    size_t const row = 2 * k;
    int64_t v_terms[2] = {};
    __m512i vsum[C];
    size_t i = 0;
    if constexpr (S == Signedness::Unsigned) {
        if (m >= 4) {
            find_vsum<C>(ys, k, vsum);
        }
        else {
            __m512i wide[1][C];
            dot_block_wide<S, 1, C, true>(x, ys, k, wide, vsum);
#pragma GCC unroll 2
            for (size_t c = 0; c < C; c++) {
                v_terms[c] = v_term<S>(vsum[c], k);
            }
            store_block_wide<S, 1, C>(wide, v_terms, shift, out, n);
            i = 1;
        }
        if (i == 0) {
#pragma GCC unroll 2
            for (size_t c = 0; c < C; c++) {
                v_terms[c] = v_term<S>(vsum[c], k);
            }
        }
    }
    for (; i + 4 <= m; i += 4) {
        __m512i wide[4][C];
        dot_block_wide<S, 4, C, false>(x + i * row, ys, k, wide, vsum);
        store_block_wide<S, 4, C>(wide, v_terms, shift, out + 8 * i * n, n);
    }
    for (; i < m; i++) {
        __m512i wide[1][C];
        dot_block_wide<S, 1, C, false>(x + i * row, ys, k, wide, vsum);
        store_block_wide<S, 1, C>(wide, v_terms, shift, out + 8 * i * n, n);
    }
}

// out[i][j] is the sum over p of u[i][p] * v[j][p], 64-bit: rows of v 2 at
// a time, and the row left over (when n is odd) as a group of 1
template <Signedness S>
void matmul_wide(
    Tensor const &u, Tensor const &v, Tensor &out, uint8_t const post_shift)
{
    size_t const m = u.type().shape().dimensions()[0];
    size_t const k = u.type().shape().dimensions()[1];
    size_t const n = v.type().shape().dimensions()[0];
    uint8_t const *const x = u.data();
    uint8_t const *const y = v.data();
    uint8_t *const o = out.data();
    size_t const row = 2 * k;

    size_t j = 0;
    for (; j + 2 <= n; j += 2) {
        matmul_columns_wide<S, 2>(
            x, m, k, n, y + j * row, post_shift, o + 8 * j);
    }
    if (j < n) {
        matmul_columns_wide<S, 1>(
            x, m, k, n, y + j * row, post_shift, o + 8 * j);
    }
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

void matmul_16(
    Tensor const &u, Tensor const &v, Tensor &out, uint8_t const post_shift)
{
    Dtype const in_dtype = u.type().dtype();
    MONAD_DEBUG_ASSERT(
        dtype_size(in_dtype) == 2 && v.type().dtype() == in_dtype);
    Dtype const out_dtype = out.type().dtype();
    auto const out_width = dtype_size(out_dtype);
    MONAD_DEBUG_ASSERT(dtype_signed(out_dtype) == dtype_signed(in_dtype));
    MONAD_DEBUG_ASSERT(out_width == 2 || out_width == 8);

    MONAD_DEBUG_ASSERT(
        u.type().shape().rank() == 2 && v.type().shape().rank() == 2 &&
        out.type().shape().rank() == 2);
    MONAD_DEBUG_ASSERT(
        v.type().shape().dimensions()[1] == u.type().shape().dimensions()[1]);
    MONAD_DEBUG_ASSERT(
        out.type().shape().dimensions()[0] ==
            u.type().shape().dimensions()[0] &&
        out.type().shape().dimensions()[1] == v.type().shape().dimensions()[0]);

    // A 16-bit result is bits post_shift to post_shift + 15 of its sum. The
    // sums take up to 48 bits (uint16: 65535 * 65535^2), but with shifts up
    // to 16 (larger ones are not allowed) those bits are in the low 32, which
    // 32-bit wrapping sums give exactly. 64-bit results need 64-bit sums.
    MONAD_DEBUG_ASSERT(out_width == 8 || post_shift <= 16);
    bool const wide_sums = out_width == 8;
    if (dtype_signed(in_dtype)) {
        if (wide_sums) {
            matmul_wide<Signedness::Signed>(u, v, out, post_shift);
        }
        else {
            matmul_narrow<Signedness::Signed>(u, v, out, post_shift);
        }
    }
    else {
        if (wide_sums) {
            matmul_wide<Signedness::Unsigned>(u, v, out, post_shift);
        }
        else {
            matmul_narrow<Signedness::Unsigned>(u, v, out, post_shift);
        }
    }
}

MONAD_GRAPH_EVAL_NAMESPACE_END
