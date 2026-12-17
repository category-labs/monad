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

#include <category/core/assert.h>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/matmul_fast.hpp>
#include <category/execution/monad/graph_eval/simd.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/unaligned.hpp>

#include <immintrin.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <type_traits>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN

// "Final" API

template <bool Signed, bool Post_shift>
void matvec_8(Tensor const &u, Tensor const &v, Tensor &out, uint8_t post_shift)
{
    MONAD_DEBUG_ASSERT(
        dtype_size(u.type().dtype()) == 1 &&
        u.type().dtype() == v.type().dtype());
    MONAD_DEBUG_ASSERT(
        dtype_size(out.type().dtype()) == 4 &&
        dtype_signed(out.type().dtype()) == dtype_signed(u.type().dtype()));
    MONAD_DEBUG_ASSERT(
        u.type().shape().rank() == 2 && v.type().shape().rank() == 2);
    MONAD_DEBUG_ASSERT(
        u.type().shape().dimensions()[1] == v.type().shape().dimensions()[1]);
    MONAD_DEBUG_ASSERT(v.type().shape().dimensions()[0] == 1);
    MONAD_DEBUG_ASSERT(out.type().shape().rank() == 2);
    MONAD_DEBUG_ASSERT(out.type().shape().dimensions()[1] == 1);

    auto const m = u.type().shape().dimensions()[0];

    MONAD_DEBUG_ASSERT(out.type().shape().dimensions()[0] == m);

    auto const n = u.type().shape().dimensions()[1];

    if constexpr (Post_shift) {
        post_shift = std::min<uint8_t>(post_shift, 63);
    }

    __m512i acc = _mm512_setzero_si512();
    __m512i correction = _mm512_setzero_si512();

    constexpr size_t elts_per_vector = VECTOR_WIDTH;

    __m512i const flip_sign = set1<uint8_t>(0x80);

    auto const step = [&acc, flip_sign](__m512i v_u, __m512i v_v) {
        // vpdpbusd takes an unsigned first operand a signed second operand,
        // but we have two signed or two unsigned operands, so we have to
        // convert one and apply a correction step.
        if constexpr (Signed) {
            // Make v_u unsigned
            __m512i const v_u_unsigned = _mm512_xor_epi64(v_u, flip_sign);
            // v_u_unsigned equals v_u + 128
            acc = _mm512_dpbusd_epi32(acc, v_u_unsigned, v_v);
        }
        else {
            // Make v_u signed
            __m512i const v_u_signed = _mm512_xor_epi64(v_u, flip_sign);
            // v_u_signed equals v_u - 128
            acc = _mm512_dpbusd_epi32(acc, v_v, v_u_signed);
        }
    };
    auto const step_correct =
        [&acc, &correction, &step, flip_sign](__m512i v_u, __m512i v_v) {
            step(v_u, v_v);
            correction = _mm512_dpbusd_epi32(correction, v_v, flip_sign);
        };

    uint8_t const *u_ptr = u.data();
    uint8_t const *const v_ptr = v.data();
    uint8_t *out_ptr = out.data();
    // First iteration computes the correction
    {
        acc = _mm512_setzero_si512();
        correction = _mm512_setzero_si512();

        size_t i = 0;
        for (; i + elts_per_vector < n; i += elts_per_vector) {
            __m512i v_u = _mm512_loadu_si512(u_ptr + i);
            __m512i v_v = _mm512_loadu_si512(v_ptr + i);
            step_correct(v_u, v_v);
        }
        if (i < n) {
            __mmask64 const mask = _bzhi_u64(~uint64_t{0}, (n - i));
            __m512i v_u = _mm512_maskz_loadu_epi8(mask, u_ptr + i);
            __m512i v_v = _mm512_maskz_loadu_epi8(mask, v_ptr + i);
            step_correct(v_u, v_v);
        }

        int32_t result = _mm512_reduce_add_epi32(sub<int32_t>(acc, correction));
        if constexpr (Post_shift) {
            if constexpr (Signed) {
                result = static_cast<int32_t>(
                    static_cast<int64_t>(result) >> post_shift);
            }
            else {
                result = static_cast<int32_t>(
                    static_cast<uint64_t>(static_cast<uint32_t>(result)) >>
                    post_shift);
            }
        }

        std::memcpy(out_ptr, &result, sizeof(result));
        u_ptr += n;
        out_ptr += sizeof(result);
    }
    for (size_t j = 1; j < m; j++) {
        acc = _mm512_setzero_si512();

        size_t i = 0;
        for (; i + elts_per_vector < n; i += elts_per_vector) {
            __m512i v_u = _mm512_loadu_si512(u_ptr + i);
            __m512i v_v = _mm512_loadu_si512(v_ptr + i);
            step(v_u, v_v);
        }
        if (i < n) {
            __mmask64 const mask = _bzhi_u64(~uint64_t{0}, (n - i));
            __m512i v_u = _mm512_maskz_loadu_epi8(mask, u_ptr + i);
            __m512i v_v = _mm512_maskz_loadu_epi8(mask, v_ptr + i);
            step(v_u, v_v);
        }

        int32_t result = _mm512_reduce_add_epi32(sub<int32_t>(acc, correction));
        if constexpr (Post_shift) {
            if constexpr (Signed) {
                result = static_cast<int32_t>(
                    static_cast<int64_t>(result) >> post_shift);
            }
            else {
                result = static_cast<int32_t>(
                    static_cast<uint64_t>(static_cast<uint32_t>(result)) >>
                    post_shift);
            }
        }

        std::memcpy(out_ptr, &result, sizeof(result));
        u_ptr += n;
        out_ptr += sizeof(result);
    }
}

template <bool Signed, bool Post_shift>
void matvec_8(Tensor const &a, Tensor const &u, Tensor &out)
{
    (void)a;
    (void)u;
    (void)out;
}

template <bool Signed, bool Post_shift>
void matmat_8(Tensor const &a, Tensor const &b, Tensor &out)
{
    (void)a;
    (void)b;
    (void)out;
}

// WIP

template <bool Signed>
uint32_t row_correction(uint8_t const *const row, size_t const k)
{
    __m512i const flip = set1<uint8_t>(0x80);
    __m512i acc = _mm512_setzero_si512();
    for (size_t i = 0; i < k; i += 64) {
        __mmask64 const mask =
            k - i >= 64 ? ~__mmask64{0} : (__mmask64{1} << (k - i)) - 1;
        __m512i const bytes = _mm512_maskz_loadu_epi8(mask, row + i);
        if constexpr (Signed) {
            acc = _mm512_dpbusd_epi32(acc, flip, bytes);
        }
        else {
            acc = _mm512_dpbusd_epi32(acc, bytes, flip);
        }
    }
    return static_cast<uint32_t>(_mm512_reduce_add_epi32(acc));
}

template <bool Signed, size_t R, size_t C>
[[gnu::always_inline]] inline void dot_block(
    uint8_t const *const x, uint8_t const *const y, size_t const k,
    uint32_t (&sums)[R][C])
{
    __m512i const flip = set1<uint8_t>(0x80);
    __m512i acc[R][C];
#pragma GCC unroll 4
    for (size_t r = 0; r < R; r++) {
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            acc[r][c] = _mm512_setzero_si512();
        }
    }
    for (size_t i = 0; i < k; i += 64) {
        __mmask64 const mask =
            k - i >= 64 ? ~__mmask64{0} : (__mmask64{1} << (k - i)) - 1;
        __m512i xs[R];
#pragma GCC unroll 4
        for (size_t r = 0; r < R; r++) {
            xs[r] = _mm512_xor_si512(
                _mm512_maskz_loadu_epi8(mask, x + r * k + i), flip);
        }
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            __m512i const row = _mm512_maskz_loadu_epi8(mask, y + c * k + i);
#pragma GCC unroll 4
            for (size_t r = 0; r < R; r++) {
                if constexpr (Signed) {
                    acc[r][c] = _mm512_dpbusd_epi32(acc[r][c], xs[r], row);
                }
                else {
                    acc[r][c] = _mm512_dpbusd_epi32(acc[r][c], row, xs[r]);
                }
            }
        }
    }
#pragma GCC unroll 4
    for (size_t r = 0; r < R; r++) {
#pragma GCC unroll 4
        for (size_t c = 0; c < C; c++) {
            sums[r][c] =
                static_cast<uint32_t>(_mm512_reduce_add_epi32(acc[r][c]));
        }
    }
}

template <size_t C, bool Signed>
void multiply_row_group(
    uint8_t const *const x, size_t const m, size_t const k, size_t const n,
    uint8_t const *const y, size_t const j0, uint32_t *const out)
{
    uint8_t const *const rows = y + j0 * k;
    uint32_t correction[C];
    for (size_t c = 0; c < C; c++) {
        correction[c] = row_correction<Signed>((rows + c * k), k);
    }

    size_t i0 = 0;
    for (; i0 + 4 <= m; i0 += 4) {
        uint32_t sums[4][C];
        dot_block<Signed>(x + i0 * k, rows, k, sums);
        for (size_t r = 0; r < 4; r++) {
            for (size_t c = 0; c < C; c++) {
                out[(i0 + r) * n + j0 + c] = sums[r][c] - correction[c];
            }
        }
    }
    for (; i0 < m; i0++) {
        uint32_t sums[1][C];
        dot_block<Signed>(x + i0 * k, rows, k, sums);
        for (size_t c = 0; c < C; c++) {
            out[i0 * n + j0 + c] = sums[0][c] - correction[c];
        }
    }
}

template <typename Sum, typename T>
using shift_t = std::conditional_t<
    std::is_signed_v<T>,
    std::conditional_t<sizeof(Sum) == 8, int64_t, __int128>, Sum>;

template <typename Sum, typename T>
using wide_t =
    std::conditional_t<2 * sizeof(T) <= sizeof(Sum), shift_t<Sum, T>, Sum>;

template <typename Sum, typename T, typename Out>
[[gnu::noinline]] void qmatmul_any(
    uint8_t const *const x_data, uint8_t const *const y_data, size_t const m,
    size_t const k, size_t const n, unsigned const bits, Out *const out)
{
    using Wide = wide_t<Sum, T>;
    using Product = std::conditional_t<
        sizeof(T) <= 2,
        std::conditional_t<std::is_signed_v<T>, int32_t, uint32_t>,
        Wide>;
    auto const *const x = as_elements<T>(x_data);
    auto const *const y = as_elements<T>(y_data);
    for (size_t i = 0; i < m; i++) {
        for (size_t j = 0; j < n; j++) {
            auto const *__restrict const x_row = x + i * k;
            auto const *__restrict const y_row = y + j * k;
            Sum sum = 0;
            for (size_t p = 0; p < k; p++) {
                auto const product = static_cast<Product>(
                    static_cast<Product>(T{x_row[p]}) *
                    static_cast<Product>(T{y_row[p]}));
                sum += static_cast<Sum>(static_cast<Wide>(product));
            }
            out[i * n + j] =
                static_cast<Out>(static_cast<shift_t<Sum, T>>(sum) >> bits);
        }
    }
}

template <bool Signed>
void matmul_8(Tensor const &x, Tensor const &y, Tensor &out)
{
    size_t const m = x.type().shape().dimensions()[0];
    size_t const k = x.type().shape().dimensions()[1];
    size_t const n = y.type().shape().dimensions()[0];
    MONAD_DEBUG_ASSERT(
        x.type().shape().rank() == 2 && y.type().shape().rank() == 2 &&
        out.type().shape().rank() == 2);
    MONAD_DEBUG_ASSERT(y.type().shape().dimensions()[1] == k);
    MONAD_DEBUG_ASSERT(
        out.type().shape().dimensions()[0] == m &&
        out.type().shape().dimensions()[1] == n);

    uint8_t const *const x_data = x.data();
    uint8_t const *const y_data = y.data();
    uint32_t *const out_data = reinterpret_cast<uint32_t *>(out.data());

    size_t j0 = 0;
    for (; j0 + 4 <= n; j0 += 4) {
        multiply_row_group<4, Signed>(x_data, m, k, n, y_data, j0, out_data);
    }
    // The rows of y left over, fewer than 4, in one group
    switch (n - j0) {
    case 3:
        multiply_row_group<3, Signed>(x_data, m, k, n, y_data, j0, out_data);
        break;
    case 2:
        multiply_row_group<2, Signed>(x_data, m, k, n, y_data, j0, out_data);
        break;
    case 1:
        multiply_row_group<1, Signed>(x_data, m, k, n, y_data, j0, out_data);
        break;
    default:
        break;
    }
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

void qmatmul_fast(
    Tensor const &x, Tensor const &y, unsigned const bits, Tensor &out)
{
    if (x.type().dtype() == Dtype::int8 && bits == 0 &&
        out.type().dtype() == Dtype::int32) {
        matmul_8<true>(x, y, out);
        return;
    }
    else if (
        x.type().dtype() == Dtype::uint8 && bits == 0 &&
        out.type().dtype() == Dtype::uint32) {
        matmul_8<false>(x, y, out);
        return;
    }
    size_t const m = x.type().shape().dimensions()[0];
    size_t const k = x.type().shape().dimensions()[1];
    size_t const n = y.type().shape().dimensions()[0];
    visit_dtype(x.type().dtype(), [&]<typename T>() {
        visit_dtype(out.type().dtype(), [&]<typename Out>() {
            Out *const outs = reinterpret_cast<Out *>(out.data());
            if (sizeof(T) <= 2 || bits + 8 * sizeof(Out) <= 64) {
                qmatmul_any<uint64_t, T>(
                    x.data(), y.data(), m, k, n, std::min(bits, 63u), outs);
            }
            else {
                qmatmul_any<unsigned __int128, T>(
                    x.data(), y.data(), m, k, n, bits, outs);
            }
        });
    });
}

MONAD_GRAPH_EVAL_NAMESPACE_END
