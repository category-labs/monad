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

// GCC 13-15 (-O2) copy a loop-carried __m512i accumulator between two
// registers every iteration when it's used after the loop through an
// intrinsic of another element type. __m512i is 8 x int64 and
// _mm512_add_epi32 works on 16 x int32, so the loop carries one type while
// the code after it reads the other. Smallest case:
//
//     __m512i a = _mm512_setzero_si512();
//     for (long i = 0; i < n; i++) a = _mm512_add_epi32(a, x[i]);
//     return _mm512_slli_epi32(a, 1);
//
// The loop becomes `vpaddd (%rdi),%zmm1,%zmm0; vmovdqa64 %zmm0,%zmm1`: one
// copy per add (two per vpdpbusd). With `return a;` there is no copy, and
// Clang never copies.

#include <category/core/assert.h>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/matmul/matmul_8.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/types.hpp>

#include <immintrin.h>

#include <cstddef>
#include <cstdint>
#include <cstring>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN
enum class Signedness
{
    Signed,
    Unsigned
};

// A loop over a row of k >= 1 bytes takes full 64-byte vectors below
// full_iteration_end(k), the largest multiple of 64 below k, then one masked load
// of the last 1 to 64 bytes, with tail_mask(k)
[[gnu::always_inline]] inline size_t full_iteration_end(size_t const k)
{
    return (k - 1) & ~size_t{63};
}

[[gnu::always_inline]] inline __mmask64 iteration_tail_mask(size_t const k)
{
    // _bzhi_u64 reads only the low 8 bits of its index; here it's 1 to 64
    return _bzhi_u64(~uint64_t{0}, static_cast<unsigned>(k - full_iteration_end(k)));
}

// vpdpbusd multiplies unsigned bytes by signed ones. Flipping the top bit of
// u's bytes makes them the right kind (int8: u + 128, unsigned; uint8:
// u - 128, signed), which adds the same bias to every row's sum: the sum a
// row of zeros gets (int8: 128 * sum(v); uint8: -128 * sum(v)). Each result
// is its row's sum minus that bias.
template <Signedness S>
[[gnu::always_inline]] inline __m512i dot_step(
    __m512i const acc, __m512i const u, __m512i const v, __m512i const flip)
{
    __m512i const x = _mm512_xor_si512(u, flip);
    if constexpr (S == Signedness::Signed) {
        return _mm512_dpbusd_epi32(acc, x, v);
    }
    else {
        return _mm512_dpbusd_epi32(acc, v, x);
    }
}

// Lane r of the result is the sum of the 16 lanes of a_r
[[gnu::always_inline]] inline __m128i
reduce4(__m512i const a0, __m512i const a1, __m512i const a2, __m512i const a3)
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

// Applies the post-shift to a chunk of R results and stores them as either
// 32-bit values (if out_width is 4) or 8-bit values (otherwise). AVX shifts
// are well-defined and do the right thing even when the shift exceeds 31.
template <Signedness S, size_t R>
[[gnu::always_inline]] inline void store(
    __m128i x, uint8_t const shift, size_t const out_width, uint8_t *const out)
{
    __m128i const count = _mm_cvtsi32_si128(shift);
    if constexpr (S == Signedness::Signed) {
        x = _mm_sra_epi32(x, count);
    }
    else {
        x = _mm_srl_epi32(x, count);
    }
    if constexpr (R == 4) {
        if (out_width == 4) {
            _mm_storeu_si128(reinterpret_cast<__m128i_u *>(out), x);
        }
        else {
            _mm_storeu_si32(out, _mm_cvtepi32_epi8(x));
        }
    }
    else {
        static_assert(R == 1);
        if (out_width == 4) {
            _mm_storeu_si32(out, x);
        }
        else {
            uint32_t wide;
            _mm_storeu_si32(&wide, x);
            *out = static_cast<uint8_t>(wide);
        }
    }
}

// The R x C block of sums of the R (1 or 4) rows of u at xs with the C (1 to
// 4) rows of v at ys, all k bytes long: the lanes of acc[r][c] add up to the
// sum of row r with row c, minus row c's bias. The bias of a row of v is the
// sum a row of zeros gets with it (see _step). With Find_bias, the biases
// come from rows of zeros in the same loop and are stored, negated, in
// neg_bias for the later calls; otherwise the accumulators start at neg_bias.
template <Signedness S, size_t R, size_t C, bool Find_bias>
[[gnu::always_inline]] inline void dot_block(
    uint8_t const *const xs, uint8_t const *const ys, size_t const k,
    __m512i const flip, __m512i (&neg_bias)[C], __m512i (&acc)[R][C])
{
    static_assert(R == 1 || R == 4);
    static_assert(C >= 1 && C <= 4);
    // Every loop over the accumulators is unrolled: GCC keeps a loop's
    // accumulators in memory
    __m512i bias[C];
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        bias[c] = _mm512_setzero_si512();
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            if constexpr (Find_bias) {
                acc[r][c] = _mm512_setzero_si512();
            }
            else {
                acc[r][c] = neg_bias[c];
            }
        }
    }
    // Without always_inline, GCC 15 makes the second call (the tail) a real
    // call in some instantiations, and the accumulators then live in memory
    auto const step = [&] [[gnu::always_inline]] (
                          size_t const i, __mmask64 const mask) {
        // Each row of u is loaded once and used with each row of v
        __m512i xb[R];
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            xb[r] = _mm512_maskz_loadu_epi8(mask, xs + r * k + i);
        }
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            __m512i const yb = _mm512_maskz_loadu_epi8(mask, ys + c * k + i);
            if constexpr (Find_bias) {
                bias[c] =
                    dot_step<S>(bias[c], _mm512_setzero_si512(), yb, flip);
            }
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                acc[r][c] = dot_step<S>(acc[r][c], xb[r], yb, flip);
            }
        }
    };
    size_t const end = full_iteration_end(k);
    for (size_t i = 0; i < end; i += 64) {
        step(i, ~__mmask64{0});
    }
    step(end, iteration_tail_mask(k));

    if constexpr (Find_bias) {
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            neg_bias[c] = _mm512_sub_epi32(_mm512_setzero_si512(), bias[c]);
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                acc[r][c] = _mm512_add_epi32(acc[r][c], neg_bias[c]);
            }
        }
    }
}

// The negated biases of the C rows of v at ys (k bytes long), as dot_block
// finds them with Find_bias, in a loop of their own. Finding them in a 4-row
// block instead makes GCC spill accumulators to the stack in that block's
// loop.
template <Signedness S, size_t C>
[[gnu::always_inline]] inline void find_bias(
    uint8_t const *const ys, size_t const k, __m512i const flip,
    __m512i (&neg_bias)[C])
{
    __m512i bias[C];
#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        bias[c] = _mm512_setzero_si512();
    }
    auto const step =
        [&] [[gnu::always_inline]] (size_t const i, __mmask64 const mask) {
#pragma GCC unroll 4
            for (size_t c = 0; c < C; c++) {
                bias[c] = dot_step<S>(
                    bias[c],
                    _mm512_setzero_si512(),
                    _mm512_maskz_loadu_epi8(mask, ys + c * k + i),
                    flip);
            }
        };
    size_t const end = full_iteration_end(k);
    for (size_t i = 0; i < end; i += 64) {
        step(i, ~__mmask64{0});
    }
    step(end, iteration_tail_mask(k));

#pragma GCC unroll 4
    for (size_t c = 0; c < C; c++) {
        neg_bias[c] = _mm512_sub_epi32(_mm512_setzero_si512(), bias[c]);
    }
}

// Reduces, shifts and stores dot_block's results at out, whose rows are n
// elements apart. With C == 4, each row of the block reduces to 4 adjacent
// results; otherwise each column reduces to R results a row of out apart
// (adjacent when n == 1).
template <Signedness S, size_t R, size_t C>
[[gnu::always_inline]] inline void store_block(
    __m512i const (&acc)[R][C], uint8_t const shift, size_t const out_width,
    uint8_t *const out, size_t const n)
{
    if constexpr (C == 4) {
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            store<S, 4>(
                reduce4(acc[r][0], acc[r][1], acc[r][2], acc[r][3]),
                shift,
                out_width,
                out + out_width * r * n);
        }
    }
    else {
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            __m128i sums;
            if constexpr (R == 4) {
                sums = reduce4(acc[0][c], acc[1][c], acc[2][c], acc[3][c]);
            }
            else {
                static_assert(R == 1);
                sums = _mm_cvtsi32_si128(_mm512_reduce_add_epi32(acc[0][c]));
            }
            if (C == 1 && n == 1) {
                // out is one column, so its R results are adjacent
                store<S, R>(sums, shift, out_width, out);
            }
            else {
                // store writes R adjacent results; these go a row of out
                // apart. Each copy has a constant size: a run-time size
                // makes GCC copy through memory (and add a stack check).
                uint8_t column[4 * R];
                store<S, R>(sums, shift, out_width, column);
#pragma GCC unroll 4
                for (size_t r = 0; r < R; r++) {
                    if (out_width == 4) {
                        std::memcpy(out + 4 * (r * n + c), column + 4 * r, 4);
                    }
                    else {
                        out[r * n + c] = column[r];
                    }
                }
            }
        }
    }
}

// Columns j to j + C - 1 of out (out points at column j of row 0), from the
// C rows of v at ys: rows of u 4 at a time, and the rows left over one at a
// time. With m >= 4 the biases come from find_bias; otherwise the first row
// also finds them.
template <Signedness S, size_t C>
void matmul_columns(
    uint8_t const *const x, size_t const m, size_t const k, size_t const n,
    uint8_t const *const ys, uint8_t const shift, size_t const out_width,
    uint8_t *const out)
{
    __m512i const flip = _mm512_set1_epi8(static_cast<char>(0x80));
    __m512i neg_bias[C];
    size_t i;
    if (m >= 4) {
        find_bias<S, C>(ys, k, flip, neg_bias);
        i = 0;
    }
    else {
        __m512i acc[1][C];
        dot_block<S, 1, C, true>(x, ys, k, flip, neg_bias, acc);
        store_block<S, 1, C>(acc, shift, out_width, out, n);
        i = 1;
    }
    for (; i + 4 <= m; i += 4) {
        __m512i acc[4][C];
        dot_block<S, 4, C, false>(x + i * k, ys, k, flip, neg_bias, acc);
        store_block<S, 4, C>(acc, shift, out_width, out + out_width * i * n, n);
    }
    for (; i < m; i++) {
        __m512i acc[1][C];
        dot_block<S, 1, C, false>(x + i * k, ys, k, flip, neg_bias, acc);
        store_block<S, 1, C>(acc, shift, out_width, out + out_width * i * n, n);
    }
}

// out[i][j] is the sum over p of u[i][p] * v[j][p]: rows of v 4 at a time,
// and the rows left over (fewer than 4) as one group
template <Signedness S>
void matmul(
    Tensor const &u, Tensor const &v, Tensor &out, uint8_t const post_shift,
    size_t const out_width)
{
    size_t const m = u.type().shape().dimensions()[0];
    size_t const k = u.type().shape().dimensions()[1];
    size_t const n = v.type().shape().dimensions()[0];
    uint8_t const *const x = u.data();
    uint8_t const *const y = v.data();
    uint8_t *const o = out.data();

    size_t j = 0;
    for (; j + 4 <= n; j += 4) {
        matmul_columns<S, 4>(
            x, m, k, n, y + j * k, post_shift, out_width, o + out_width * j);
    }
    switch (n - j) {
    case 3:
        matmul_columns<S, 3>(
            x, m, k, n, y + j * k, post_shift, out_width, o + out_width * j);
        break;
    case 2:
        matmul_columns<S, 2>(
            x, m, k, n, y + j * k, post_shift, out_width, o + out_width * j);
        break;
    case 1:
        matmul_columns<S, 1>(
            x, m, k, n, y + j * k, post_shift, out_width, o + out_width * j);
        break;
    default:
        break;
    }
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

void matmul_8(
    Tensor const &u, Tensor const &v, Tensor &out, uint8_t const post_shift)
{
    Dtype const in_dtype = u.type().dtype();
    MONAD_DEBUG_ASSERT(
        dtype_size(in_dtype) == 1 && v.type().dtype() == in_dtype);
    Dtype const out_dtype = out.type().dtype();
    auto const out_width = dtype_size(out_dtype);
    MONAD_DEBUG_ASSERT(dtype_signed(out_dtype) == dtype_signed(in_dtype));
    MONAD_DEBUG_ASSERT(out_width == 1 || out_width == 4);

    MONAD_DEBUG_ASSERT(
        u.type().shape().rank() == 2 && v.type().shape().rank() == 2 &&
        out.type().shape().rank() == 2);
    MONAD_DEBUG_ASSERT(
        v.type().shape().dimensions()[1] == u.type().shape().dimensions()[1]);
    MONAD_DEBUG_ASSERT(
        out.type().shape().dimensions()[0] ==
            u.type().shape().dimensions()[0] &&
        out.type().shape().dimensions()[1] == v.type().shape().dimensions()[0]);

    if (dtype_signed(in_dtype)) {
        matmul<Signedness::Signed>(u, v, out, post_shift, out_width);
    }
    else {
        matmul<Signedness::Unsigned>(u, v, out, post_shift, out_width);
    }
}

MONAD_GRAPH_EVAL_NAMESPACE_END
