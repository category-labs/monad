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

#include <category/core/likely.h>
#include <category/core/runtime/uint256/intrinsics.hpp>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/constants.hpp>
#include <category/execution/monad/graph_eval/fixed_point.hpp>
#include <category/execution/monad/graph_eval/graph_eval_error.hpp>
#include <category/execution/monad/graph_eval/graphcode.hpp>
#include <category/execution/monad/graph_eval/scalar.hpp>
#include <category/execution/monad/graph_eval/unaligned.hpp>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#include <limits>
#include <type_traits>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN

constexpr size_t VECTOR_WIDTH = 64; // AVX512

// Vector utilities

template <dtype_t T>
[[gnu::always_inline]]
inline __m512i shl(__m512i x, uint8_t shift)
{
    if constexpr (sizeof(T) == 1) {
        // No native 8-bit shift; shift as 16-bit then mask
        __m512i const mask =
            _mm512_set1_epi8(static_cast<int8_t>(0xffu << shift));
        __m512i const shifted = _mm512_slli_epi16(x, shift);
        return _mm512_and_si512(shifted, mask);
    }
    else if constexpr (sizeof(T) == 2) {
        return _mm512_slli_epi16(x, shift);
    }
    else if constexpr (sizeof(T) == 4) {
        return _mm512_slli_epi32(x, shift);
    }
    else if constexpr (sizeof(T) == 8) {
        return _mm512_slli_epi64(x, shift);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]]
inline __m512i set1(T x)
{
    if constexpr (sizeof(T) == 1) {
        return _mm512_set1_epi8(static_cast<int8_t>(x));
    }
    else if constexpr (sizeof(T) == 2) {
        return _mm512_set1_epi16(static_cast<int16_t>(x));
    }
    else if constexpr (sizeof(T) == 4) {
        return _mm512_set1_epi32(static_cast<int32_t>(x));
    }
    else if constexpr (sizeof(T) == 8) {
        return _mm512_set1_epi64(static_cast<int64_t>(x));
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i add(__m512i const x, __m512i const y)
{
    if constexpr (sizeof(T) == 1) {
        return _mm512_add_epi8(x, y);
    }
    else if constexpr (sizeof(T) == 2) {
        return _mm512_add_epi16(x, y);
    }
    else if constexpr (sizeof(T) == 4) {
        return _mm512_add_epi32(x, y);
    }
    else if constexpr (sizeof(T) == 8) {
        return _mm512_add_epi64(x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i sub(__m512i const x, __m512i const y)
{
    if constexpr (sizeof(T) == 1) {
        return _mm512_sub_epi8(x, y);
    }
    else if constexpr (sizeof(T) == 2) {
        return _mm512_sub_epi16(x, y);
    }
    else if constexpr (sizeof(T) == 4) {
        return _mm512_sub_epi32(x, y);
    }
    else if constexpr (sizeof(T) == 8) {
        return _mm512_sub_epi64(x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i shr(__m512i const x, uint8_t const shift)
{
    if constexpr (sizeof(T) == 1) {
        // No 8-bit shift: shifted as 16-bit lanes, with the bits that move in
        // from the byte above cleared
        __m512i const mask =
            _mm512_set1_epi8(static_cast<int8_t>(0xffu >> shift));
        if constexpr (std::is_unsigned_v<T>) {
            return _mm512_and_si512(_mm512_srli_epi16(x, shift), mask);
        }
        else {
            // x + 128 is x's bits with the top one flipped, and not negative;
            // shifted logically, it's (x >> shift) + (128 >> shift)
            __m512i const top = _mm512_set1_epi8(static_cast<int8_t>(0x80));
            __m512i const biased = _mm512_and_si512(
                _mm512_srli_epi16(_mm512_xor_si512(x, top), shift), mask);
            return _mm512_sub_epi8(
                biased, _mm512_set1_epi8(static_cast<int8_t>(0x80u >> shift)));
        }
    }
    else if constexpr (std::is_unsigned_v<T>) {
        if constexpr (sizeof(T) == 2) {
            return _mm512_srli_epi16(x, shift);
        }
        else if constexpr (sizeof(T) == 4) {
            return _mm512_srli_epi32(x, shift);
        }
        else if constexpr (sizeof(T) == 8) {
            return _mm512_srli_epi64(x, shift);
        }
        else {
            static_assert(false);
        }
    }
    else {
        if constexpr (sizeof(T) == 2) {
            return _mm512_srai_epi16(x, shift);
        }
        else if constexpr (sizeof(T) == 4) {
            return _mm512_srai_epi32(x, shift);
        }
        else if constexpr (sizeof(T) == 8) {
            return _mm512_srai_epi64(x, shift);
        }
        else {
            static_assert(false);
        }
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __mmask64 lt(__m512i const x, __m512i const y)
{
    if constexpr (std::is_same_v<T, uint8_t>) {
        return _mm512_cmplt_epu8_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int8_t>) {
        return _mm512_cmplt_epi8_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint16_t>) {
        return _mm512_cmplt_epu16_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int16_t>) {
        return _mm512_cmplt_epi16_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint32_t>) {
        return _mm512_cmplt_epu32_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int32_t>) {
        return _mm512_cmplt_epi32_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint64_t>) {
        return _mm512_cmplt_epu64_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int64_t>) {
        return _mm512_cmplt_epi64_mask(x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __mmask64 le(__m512i const x, __m512i const y)
{
    if constexpr (std::is_same_v<T, uint8_t>) {
        return _mm512_cmple_epu8_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int8_t>) {
        return _mm512_cmple_epi8_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint16_t>) {
        return _mm512_cmple_epu16_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int16_t>) {
        return _mm512_cmple_epi16_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint32_t>) {
        return _mm512_cmple_epu32_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int32_t>) {
        return _mm512_cmple_epi32_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint64_t>) {
        return _mm512_cmple_epu64_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, int64_t>) {
        return _mm512_cmple_epi64_mask(x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
    requires std::is_unsigned_v<T>
[[gnu::always_inline]] inline __mmask64 eq(__m512i const x, __m512i const y)
{
    if constexpr (std::is_same_v<T, uint8_t>) {
        return _mm512_cmpeq_epu8_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint16_t>) {
        return _mm512_cmpeq_epu16_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint32_t>) {
        return _mm512_cmpeq_epu32_mask(x, y);
    }
    else if constexpr (std::is_same_v<T, uint64_t>) {
        return _mm512_cmpeq_epu64_mask(x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i
mask_add(__mmask64 const mask, __m512i const x, __m512i const y)
{
    if constexpr (sizeof(T) == 1) {
        return _mm512_mask_add_epi8(x, mask, x, y);
    }
    else if constexpr (sizeof(T) == 2) {
        return _mm512_mask_add_epi16(x, static_cast<__mmask32>(mask), x, y);
    }
    else if constexpr (sizeof(T) == 4) {
        return _mm512_mask_add_epi32(x, static_cast<__mmask16>(mask), x, y);
    }
    else if constexpr (sizeof(T) == 8) {
        return _mm512_mask_add_epi64(x, static_cast<__mmask8>(mask), x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i
mask_sub(__mmask64 const mask, __m512i const x, __m512i const y)
{
    if constexpr (sizeof(T) == 1) {
        return _mm512_mask_sub_epi8(x, mask, x, y);
    }
    else if constexpr (sizeof(T) == 2) {
        return _mm512_mask_sub_epi16(x, static_cast<__mmask32>(mask), x, y);
    }
    else if constexpr (sizeof(T) == 4) {
        return _mm512_mask_sub_epi32(x, static_cast<__mmask16>(mask), x, y);
    }
    else if constexpr (sizeof(T) == 8) {
        return _mm512_mask_sub_epi64(x, static_cast<__mmask8>(mask), x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i max(__m512i const x, __m512i const y)
{
    if constexpr (std::is_same_v<T, uint8_t>) {
        return _mm512_max_epu8(x, y);
    }
    else if constexpr (std::is_same_v<T, int8_t>) {
        return _mm512_max_epi8(x, y);
    }
    else if constexpr (std::is_same_v<T, uint16_t>) {
        return _mm512_max_epu16(x, y);
    }
    else if constexpr (std::is_same_v<T, int16_t>) {
        return _mm512_max_epi16(x, y);
    }
    else if constexpr (std::is_same_v<T, uint32_t>) {
        return _mm512_max_epu32(x, y);
    }
    else if constexpr (std::is_same_v<T, int32_t>) {
        return _mm512_max_epi32(x, y);
    }
    else if constexpr (std::is_same_v<T, uint64_t>) {
        return _mm512_max_epu64(x, y);
    }
    else if constexpr (std::is_same_v<T, int64_t>) {
        return _mm512_max_epi64(x, y);
    }
    else {
        static_assert(false);
    }
}

template <dtype_t T>
[[gnu::always_inline]] inline __m512i min(__m512i const x, __m512i const y)
{
    if constexpr (std::is_same_v<T, uint8_t>) {
        return _mm512_min_epu8(x, y);
    }
    else if constexpr (std::is_same_v<T, int8_t>) {
        return _mm512_min_epi8(x, y);
    }
    else if constexpr (std::is_same_v<T, uint16_t>) {
        return _mm512_min_epu16(x, y);
    }
    else if constexpr (std::is_same_v<T, int16_t>) {
        return _mm512_min_epi16(x, y);
    }
    else if constexpr (std::is_same_v<T, uint32_t>) {
        return _mm512_min_epu32(x, y);
    }
    else if constexpr (std::is_same_v<T, int32_t>) {
        return _mm512_min_epi32(x, y);
    }
    else if constexpr (std::is_same_v<T, uint64_t>) {
        return _mm512_min_epu64(x, y);
    }
    else if constexpr (std::is_same_v<T, int64_t>) {
        return _mm512_min_epi64(x, y);
    }
    else {
        static_assert(false);
    }
}

// Scalar kernels

// TODO: add an explanation
// * Mention the masked store fwd failure
// * Mention the requirement for p_out to have extra capacity
// * Mention we can remove the masked load often, but we need more
//   bytecode padding to ensure we can read past graph literals

template <dtype_t T, dtype_t R = T, typename F>
[[gnu::always_inline]] inline void unary_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x, size_t n_elts,
    F const f)
{
    constexpr size_t elts_per_vector =
        VECTOR_WIDTH / std::max(sizeof(T), sizeof(R));
    constexpr size_t in_bytes = elts_per_vector * sizeof(T);
    constexpr size_t out_bytes = elts_per_vector * sizeof(R);
    size_t i = 0;
    for (; i + elts_per_vector <= n_elts; i += elts_per_vector) {
        uint8_t const *const p = p_x + i * sizeof(T);
        __m512i v_x;
        // Load in_bytes into a vector register
        if constexpr (in_bytes == 64) {
            v_x = _mm512_loadu_si512(p);
        }
        else if constexpr (in_bytes == 32) {
            v_x = _mm512_castsi256_si512(
                _mm256_loadu_si256(reinterpret_cast<__m256i const *>(p)));
        }
        else if constexpr (in_bytes == 16) {
            v_x = _mm512_castsi128_si512(
                _mm_loadu_si128(reinterpret_cast<__m128i const *>(p)));
        }
        else if constexpr (in_bytes == 8) {
            v_x = _mm512_castsi128_si512(_mm_loadu_si64(p));
        }
        else {
            static_assert(false);
        }
        __m512i const v_out = f(v_x);
        // GCC makes this one plain store of 64, 32, 16 or 8 bytes
        std::memcpy(p_out + i * sizeof(R), &v_out, out_bytes);
    }
    if (i < n_elts) {
        __mmask64 const mask =
            _bzhi_u64(~uint64_t{0}, (n_elts - i) * sizeof(T));
        __m512i const v_out =
            f(_mm512_maskz_loadu_epi8(mask, p_x + i * sizeof(T)));
        std::memcpy(p_out + i * sizeof(R), &v_out, out_bytes);
    }
}

template <dtype_t T, dtype_t R = T, typename F>
[[gnu::always_inline]] inline void binary_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts, F const f)
{
    static_assert(sizeof(R) <= sizeof(T));
    constexpr size_t elts_per_vector = VECTOR_WIDTH / sizeof(T);
    size_t i = 0;
    for (; i + elts_per_vector <= n_elts; i += elts_per_vector) {
        __m512i const v_x = _mm512_loadu_si512(p_x + i * sizeof(T));
        __m512i const v_y = _mm512_loadu_si512(p_y + i * sizeof(T));
        __m512i const v_out = f(v_x, v_y);
        // GCC makes this one plain store of 64, 32, 16 or 8 bytes
        std::memcpy(p_out + i * sizeof(R), &v_out, elts_per_vector * sizeof(R));
    }
    if (i < n_elts) {
        __mmask64 const mask =
            _bzhi_u64(~uint64_t{0}, (n_elts - i) * sizeof(T));
        __m512i const v_x = _mm512_maskz_loadu_epi8(mask, p_x + i * sizeof(T));
        __m512i const v_y = _mm512_maskz_loadu_epi8(mask, p_y + i * sizeof(T));
        __m512i const v_out = f(v_x, v_y);
        std::memcpy(p_out + i * sizeof(R), &v_out, elts_per_vector * sizeof(R));
    }
}

template <dtype_t T>
    requires std::is_unsigned_v<T>
GraphEvalError add_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            return add<T>(v_x, v_y);
        });
    return GraphEvalError::Success;
}

template <dtype_t T>
    requires std::is_unsigned_v<T>
GraphEvalError sub_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            return sub<T>(v_x, v_y);
        });
    return GraphEvalError::Success;
}

template <dtype_t T>
    requires std::is_unsigned_v<T>
GraphEvalError mul_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            if constexpr (sizeof(T) == 1) {
                // AVX512 does not have a native 8x8->8 multiply, so we emulate
                // it by doing two 16x16->16 multiplies.
                __m512i const even_bytes = _mm512_mullo_epi16(v_x, v_y);
                __m512i const odd_bytes = _mm512_mullo_epi16(
                    _mm512_srli_epi16(v_x, 8),
                    _mm512_and_si512(v_y, _mm512_set1_epi16(-256)));
                // TODO: make sure this is being hoisted out of the loop
                __mmask64 const mask = uint64_t{0xAAAAAAAAAAAAAAAA};
                return _mm512_mask_blend_epi8(mask, even_bytes, odd_bytes);
            }
            else if constexpr (sizeof(T) == 2) {
                return _mm512_mullo_epi16(v_x, v_y);
            }
            else if constexpr (sizeof(T) == 4) {
                return _mm512_mullo_epi32(v_x, v_y);
            }
            else if constexpr (sizeof(T) == 8) {
                return _mm512_mullo_epi64(v_x, v_y);
            }
            else {
                static_assert(false);
            }
        });
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError qmul_kernel(
    uint8_t frac_bits, uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    if constexpr (sizeof(T) == 8) {
        // TODO: look into vectorizing
        for (size_t i = 0; i < n_elts; i++) {
            T x;
            std::memcpy(&x, p_x + i * sizeof(T), sizeof(T));
            T y;
            std::memcpy(&y, p_y + i * sizeof(T), sizeof(T));
            T const out = q_mul(x, y, frac_bits);
            std::memcpy(p_out + i * sizeof(T), &out, sizeof(T));
        }
    }
    else {
        // Vectorized wide multiplication then shift.
        // For 8/32 bits this is done by separating even and odd elements,
        // widening to 16/64 bits and multiplying.
        // For 16 bits, AVX512 has mulhi/mullo so we don't need the split.
        // For the post-shift, we never need arithmetic shift: the full
        // product has 2w bits and the requantization right-shifts by at
        // most w so we never read any bits past the most significant bit
        // of the full product.
        constexpr int w = 8 * sizeof(T);
        __m128i const right = _mm_cvtsi32_si128(frac_bits);
        __m128i const left = _mm_cvtsi32_si128(w - frac_bits);
        binary_kernel<T>(
            p_out,
            p_x,
            p_y,
            n_elts,
            [right, left](__m512i const v_x, __m512i const v_y) -> __m512i {
                if constexpr (sizeof(T) == 1) {
                    __m512i const high_bytes = _mm512_set1_epi16(-256);
                    __m512i const v_x_even = _mm512_slli_epi16(v_x, 8);
                    __m512i const v_y_even = _mm512_slli_epi16(v_y, 8);
                    __m512i const v_x_odd = _mm512_and_si512(v_x, high_bytes);
                    __m512i const v_y_odd = _mm512_and_si512(v_y, high_bytes);
                    __m512i even;
                    __m512i odd;
                    if constexpr (std::is_signed_v<T>) {
                        even = _mm512_mulhi_epi16(v_x_even, v_y_even);
                        odd = _mm512_mulhi_epi16(v_x_odd, v_y_odd);
                    }
                    else {
                        even = _mm512_mulhi_epu16(v_x_even, v_y_even);
                        odd = _mm512_mulhi_epu16(v_x_odd, v_y_odd);
                    }
                    __mmask64 const odd_bytes_mask = 0xAAAAAAAAAAAAAAAA;
                    return _mm512_mask_blend_epi8(
                        odd_bytes_mask,
                        _mm512_srl_epi16(even, right),
                        _mm512_sll_epi16(odd, left));
                }
                else if constexpr (sizeof(T) == 2) {
                    __m512i const low = _mm512_mullo_epi16(v_x, v_y);
                    __m512i high;
                    if constexpr (std::is_signed_v<T>) {
                        high = _mm512_mulhi_epi16(v_x, v_y);
                    }
                    else {
                        high = _mm512_mulhi_epu16(v_x, v_y);
                    }
                    return _mm512_or_si512(
                        _mm512_srl_epi16(low, right),
                        _mm512_sll_epi16(high, left));
                }
                else if constexpr (sizeof(T) == 4) {
                    static_assert(sizeof(T) == 4);
                    __m512i const v_x_odd = _mm512_srli_epi64(v_x, 32);
                    __m512i const v_y_odd = _mm512_srli_epi64(v_y, 32);
                    __m512i even;
                    __m512i odd;
                    if constexpr (std::is_signed_v<T>) {
                        even = _mm512_mul_epi32(v_x, v_y);
                        odd = _mm512_mul_epi32(v_x_odd, v_y_odd);
                    }
                    else {
                        even = _mm512_mul_epu32(v_x, v_y);
                        odd = _mm512_mul_epu32(v_x_odd, v_y_odd);
                    }
                    __mmask16 const odd_elements = 0xAAAA;
                    return _mm512_mask_blend_epi32(
                        odd_elements,
                        _mm512_srl_epi64(even, right),
                        _mm512_sll_epi64(odd, left));
                }
                else {
                    static_assert(false);
                }
            });
    }
    return GraphEvalError::Success;
}

// a * 2^bits / b, truncated toward zero and wrapping to T.
// Requires b ≠ 0 and 0 ≤ bits ≤ 8 * sizeof(T)
template <dtype_t T>
[[gnu::always_inline]] inline T q_div(T const a, T const b, unsigned const bits)
{
    // TODO: delete the version in fixed_point.hpp
    using TU = std::make_unsigned_t<T>;
    auto abs_a = static_cast<TU>(a);
    auto abs_b = static_cast<TU>(b);
    bool negative = false;
    if constexpr (std::is_signed_v<T>) {
        if (a < 0) {
            abs_a = static_cast<TU>(TU{0} - abs_a);
        }
        if (b < 0) {
            abs_b = static_cast<TU>(TU{0} - abs_b);
        }
        negative = (a < 0) != (b < 0);
    }
    uint64_t quotient;
    if constexpr (sizeof(T) <= 4) {
        // |a| * 2^bits fits in 64 bits
        quotient = (uint64_t{abs_a} << bits) / abs_b;
    }
    else if constexpr (sizeof(T) == 8) {
        // The 128/64->64 division intrinsic traps if the quotient doesn't fit
        // in 64 bits, so we pre-reduce the upper 64 bits modulo |b|. This is
        // fine because it only affects the bits of the quotient that would get
        // truncated anyway.
        auto const dividend = static_cast<unsigned __int128>(abs_a) << bits;
        auto hi = static_cast<uint64_t>(dividend >> 64);
        auto const lo = static_cast<uint64_t>(dividend);
        if (hi >= abs_b) {
            hi %= abs_b;
        }
        quotient = monad::uint256::intrinsics::div(hi, lo, abs_b).quot;
    }
    else {
        static_assert(false);
    }
    return static_cast<T>(negative ? uint64_t{0} - quotient : quotient);
}

template <dtype_t T>
GraphEvalError qdiv_kernel(
    uint8_t frac_bits, uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    using TU = std::make_unsigned_t<T>;
    constexpr size_t elts_per_vector = VECTOR_WIDTH / sizeof(T);
    __m512i const ones = _mm512_set1_epi32(-1);
    __m512i least = ones;
    size_t checked = 0;
    for (; checked + elts_per_vector <= n_elts; checked += elts_per_vector) {
        least = min<TU>(least, _mm512_loadu_si512(p_y + checked * sizeof(T)));
    }
    if (checked < n_elts) {
        __mmask64 const mask =
            _bzhi_u64(~uint64_t{0}, (n_elts - checked) * sizeof(T));
        // Unlike all other vector loop tails, elements past the last are
        // read as 1 to ensure they don't fail as zero-divisors
        least = min<TU>(
            least,
            _mm512_mask_loadu_epi8(ones, mask, p_y + checked * sizeof(T)));
    }
    if (MONAD_UNLIKELY(eq<TU>(least, _mm512_setzero_si512()) != 0)) {
        return GraphEvalError::DivisionByZero;
    }
    // TODO: Replace with a faster version
    // See https://sneller.ai/blog/avx512-int-div/
    for (size_t i = 0; i < n_elts; i++) {
        T x;
        std::memcpy(&x, p_x + i * sizeof(T), sizeof(T));
        T y;
        std::memcpy(&y, p_y + i * sizeof(T), sizeof(T));
        T const out = q_div(x, y, frac_bits);
        std::memcpy(p_out + i * sizeof(T), &out, sizeof(T));
    }
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError isqrt_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x, size_t n_elts)
{
    if constexpr (std::is_signed_v<T>) {
        constexpr size_t elts_per_vector = VECTOR_WIDTH / sizeof(T);
        __m512i any = _mm512_setzero_si512();
        size_t i = 0;
        for (; i + elts_per_vector <= n_elts; i += elts_per_vector) {
            any = _mm512_or_si512(any, _mm512_loadu_si512(p_x + i * sizeof(T)));
        }
        if (i < n_elts) {
            __mmask64 const mask =
                _bzhi_u64(~uint64_t{0}, (n_elts - i) * sizeof(T));
            any = _mm512_or_si512(
                any, _mm512_maskz_loadu_epi8(mask, p_x + i * sizeof(T)));
        }
        if (MONAD_UNLIKELY(lt<T>(any, _mm512_setzero_si512()) != 0)) {
            return GraphEvalError::DomainError;
        }
    }
    using TU = std::make_unsigned_t<T>;
    unary_kernel<TU>(p_out, p_x, n_elts, [](__m512i v_x) -> __m512i {
        __m512i root = _mm512_setzero_si512();
        __m512i bit = set1<TU>(TU{1} << (8 * sizeof(TU) - 2));
        for (size_t step = 0; step < 4 * sizeof(TU); step++) {
            __m512i trial = add<TU>(root, bit);
            __mmask64 const fits = le<TU>(trial, v_x);
            v_x = mask_sub<TU>(fits, v_x, trial);
            root = mask_add<TU>(fits, shr<TU>(root, 1), bit);
            bit = shr<TU>(bit, 2);
        }
        return root;
    });
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError divc_kernel(
    uint64_t const divisor, uint8_t *__restrict p_out,
    uint8_t const *__restrict p_x, size_t n_elts)
{
    // Validation has already checked for a zero divisor
    if (std::has_single_bit(divisor)) {
        // Division by a power of two implemented as a shift.
        auto const shift = static_cast<uint8_t>(std::countr_zero(divisor));
        if (shift >= 8 * sizeof(T)) {
            // |x| < 2^shift, so every quotient is 0
            std::memset(p_out, 0, n_elts * sizeof(T));
            return GraphEvalError::Success;
        }
        if constexpr (std::is_signed_v<T>) {
            // divc must round towards zero, as division does, so for negative
            // numerators we need to add 2^shift-1 ahead of time (which cannot
            // overflow).
            __m512i const bias =
                set1<T>(static_cast<T>((uint64_t{1} << shift) - 1));
            unary_kernel<T>(
                p_out, p_x, n_elts, [shift, bias](__m512i const v_x) {
                    __mmask64 const negative =
                        lt<T>(v_x, _mm512_setzero_si512());
                    return shr<T>(mask_add<T>(negative, v_x, bias), shift);
                });
        }
        else {
            unary_kernel<T>(p_out, p_x, n_elts, [shift](__m512i const v_x) {
                return shr<T>(v_x, shift);
            });
        }
        return GraphEvalError::Success;
    }
    for (size_t i = 0; i < n_elts; i++) {
        // TODO: simplify this.
        T x;
        std::memcpy(&x, p_x + i * sizeof(T), sizeof(T));

        T out;
        if constexpr (std::is_signed_v<T>) {
            uint64_t const magnitude =
                x < 0 ? uint64_t{0} - static_cast<uint64_t>(x)
                      : static_cast<uint64_t>(x);
            uint64_t const quotient = magnitude / divisor;
            out = static_cast<T>(x < 0 ? uint64_t{0} - quotient : quotient);
        }
        else {
            out = static_cast<T>(static_cast<uint64_t>(x) / divisor);
        }

        std::memcpy(p_out + i * sizeof(T), &out, sizeof(T));
    }
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError lt_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T, uint8_t>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            __mmask64 const lt_mask = lt<T>(v_x, v_y);
            return _mm512_maskz_set1_epi8(lt_mask, 1);
        });
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError le_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T, uint8_t>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            __mmask64 const le_mask = le<T>(v_x, v_y);
            return _mm512_maskz_set1_epi8(le_mask, 1);
        });
    return GraphEvalError::Success;
}

// Equality doesn't depend on signedness, so signed dtypes use the kernel for
// the unsigned dtype of the same width
template <dtype_t T>
    requires std::is_unsigned_v<T>
GraphEvalError eq_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T, uint8_t>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            __mmask64 const eq_mask = eq<T>(v_x, v_y);
            return _mm512_maskz_set1_epi8(eq_mask, 1);
        });
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError min_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            return min<T>(v_x, v_y);
        });
    return GraphEvalError::Success;
}

template <dtype_t T>
GraphEvalError max_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x,
    uint8_t const *__restrict p_y, size_t n_elts)
{
    binary_kernel<T>(
        p_out, p_x, p_y, n_elts, [](__m512i const v_x, __m512i const v_y) {
            return max<T>(v_x, v_y);
        });
    return GraphEvalError::Success;
}

template <dtype_t InT, dtype_t OutT>
[[gnu::always_inline]]
inline __m512i unsigned_widen(__m512i v_x)
    requires std::is_unsigned_v<InT> && std::is_unsigned_v<OutT> &&
             (sizeof(InT) < sizeof(OutT))
{
    if constexpr (sizeof(InT) == 1 && sizeof(OutT) == 2) {
        return _mm512_cvtepu8_epi16(_mm512_castsi512_si256(v_x));
    }
    else if constexpr (sizeof(InT) == 1 && sizeof(OutT) == 4) {
        return _mm512_cvtepu8_epi32(_mm512_castsi512_si128(v_x));
    }
    else if constexpr (sizeof(InT) == 1 && sizeof(OutT) == 8) {
        return _mm512_cvtepu8_epi64(_mm512_castsi512_si128(v_x));
    }
    else if constexpr (sizeof(InT) == 2 && sizeof(OutT) == 4) {
        return _mm512_cvtepu16_epi32(_mm512_castsi512_si256(v_x));
    }
    else if constexpr (sizeof(InT) == 2 && sizeof(OutT) == 8) {
        return _mm512_cvtepu16_epi64(_mm512_castsi512_si128(v_x));
    }
    else if constexpr (sizeof(InT) == 4 && sizeof(OutT) == 8) {
        return _mm512_cvtepu32_epi64(_mm512_castsi512_si256(v_x));
    }
    else {
        static_assert(false);
    }
}

template <dtype_t InT, dtype_t OutT>
[[gnu::always_inline]]
inline __m512i unsigned_narrow(__m512i v_x)
    requires std::is_unsigned_v<InT> && std::is_unsigned_v<OutT> &&
             (sizeof(InT) > sizeof(OutT))
{
    if constexpr (sizeof(InT) == 8 && sizeof(OutT) == 1) {
        return _mm512_castsi128_si512(_mm512_cvtusepi64_epi8(v_x));
    }
    else if constexpr (sizeof(InT) == 8 && sizeof(OutT) == 2) {
        return _mm512_castsi128_si512(_mm512_cvtusepi64_epi16(v_x));
    }
    else if constexpr (sizeof(InT) == 8 && sizeof(OutT) == 4) {
        return _mm512_castsi256_si512(_mm512_cvtusepi64_epi32(v_x));
    }
    else if constexpr (sizeof(InT) == 4 && sizeof(OutT) == 1) {
        return _mm512_castsi128_si512(_mm512_cvtusepi32_epi8(v_x));
    }
    else if constexpr (sizeof(InT) == 4 && sizeof(OutT) == 2) {
        return _mm512_castsi256_si512(_mm512_cvtusepi32_epi16(v_x));
    }
    else if constexpr (sizeof(InT) == 2 && sizeof(OutT) == 1) {
        return _mm512_castsi256_si512(_mm512_cvtusepi16_epi8(v_x));
    }
    else {
        static_assert(false);
    }
}

template <dtype_t InT, dtype_t OutT>
[[gnu::always_inline]]
inline __m512i signed_widen(__m512i v_x)
    requires std::is_signed_v<InT> && std::is_signed_v<OutT> &&
             (sizeof(InT) < sizeof(OutT))
{
    if constexpr (sizeof(InT) == 1 && sizeof(OutT) == 2) {
        return _mm512_cvtepi8_epi16(_mm512_castsi512_si256(v_x));
    }
    else if constexpr (sizeof(InT) == 1 && sizeof(OutT) == 4) {
        return _mm512_cvtepi8_epi32(_mm512_castsi512_si128(v_x));
    }
    else if constexpr (sizeof(InT) == 1 && sizeof(OutT) == 8) {
        return _mm512_cvtepi8_epi64(_mm512_castsi512_si128(v_x));
    }
    else if constexpr (sizeof(InT) == 2 && sizeof(OutT) == 4) {
        return _mm512_cvtepi16_epi32(_mm512_castsi512_si256(v_x));
    }
    else if constexpr (sizeof(InT) == 2 && sizeof(OutT) == 8) {
        return _mm512_cvtepi16_epi64(_mm512_castsi512_si128(v_x));
    }
    else if constexpr (sizeof(InT) == 4 && sizeof(OutT) == 8) {
        return _mm512_cvtepi32_epi64(_mm512_castsi512_si256(v_x));
    }
    else {
        static_assert(false);
    }
}

template <dtype_t InT, dtype_t OutT>
[[gnu::always_inline]]
inline __m512i signed_narrow(__m512i v_x)
    requires std::is_signed_v<InT> && std::is_signed_v<OutT> &&
             (sizeof(InT) > sizeof(OutT))
{
    if constexpr (sizeof(InT) == 8 && sizeof(OutT) == 1) {
        return _mm512_castsi128_si512(_mm512_cvtsepi64_epi8(v_x));
    }
    else if constexpr (sizeof(InT) == 8 && sizeof(OutT) == 2) {
        return _mm512_castsi128_si512(_mm512_cvtsepi64_epi16(v_x));
    }
    else if constexpr (sizeof(InT) == 8 && sizeof(OutT) == 4) {
        return _mm512_castsi256_si512(_mm512_cvtsepi64_epi32(v_x));
    }
    else if constexpr (sizeof(InT) == 4 && sizeof(OutT) == 1) {
        return _mm512_castsi128_si512(_mm512_cvtsepi32_epi8(v_x));
    }
    else if constexpr (sizeof(InT) == 4 && sizeof(OutT) == 2) {
        return _mm512_castsi256_si512(_mm512_cvtsepi32_epi16(v_x));
    }
    else if constexpr (sizeof(InT) == 2 && sizeof(OutT) == 1) {
        return _mm512_castsi256_si512(_mm512_cvtsepi16_epi8(v_x));
    }
    else {
        static_assert(false);
    }
}

template <dtype_t InT, dtype_t OutT>
GraphEvalError saturate_kernel(
    uint8_t *__restrict p_out, uint8_t const *__restrict p_x, size_t n_elts)
{
    if constexpr (std::is_same_v<InT, OutT>) {
        std::memcpy(p_out, p_x, n_elts * sizeof(InT));
    }
    else {
        __m512i const zero = _mm512_setzero_si512();
        // When narrowing an unsigned InT to a signed OutT, clamp to
        // signed_out_max first.
        __m512i signed_out_max = _mm512_setzero_si512();
        if constexpr (
            std::is_unsigned_v<InT> && std::is_signed_v<OutT> &&
            sizeof(OutT) <= sizeof(InT)) {
            constexpr OutT m = std::numeric_limits<OutT>::max();
            signed_out_max = set1<OutT>(m);
        }
        unary_kernel<InT, OutT>(
            p_out, p_x, n_elts, [zero, signed_out_max](__m512i v_x) -> __m512i {
                // These are only used in the unsigned and signed paths
                // respectively.
                (void)zero;
                (void)signed_out_max;
                if constexpr (std::is_unsigned_v<OutT>) {
                    if constexpr (std::is_signed_v<InT>) {
                        // Clamp to positive before narrowing or widening
                        v_x = max<InT>(v_x, zero);
                    }
                    if constexpr (sizeof(OutT) > sizeof(InT)) {
                        v_x = unsigned_widen<std::make_unsigned_t<InT>, OutT>(
                            v_x);
                    }
                    else if constexpr (sizeof(OutT) < sizeof(InT)) {
                        v_x = unsigned_narrow<std::make_unsigned_t<InT>, OutT>(
                            v_x);
                    }
                    else {
                        // Nothing to be done
                    }
                }
                else if constexpr (
                    std::is_unsigned_v<InT> && sizeof(OutT) > sizeof(InT)) {
                    // Every InT value fits in OutT, zero-extend as unsigned.
                    v_x = unsigned_widen<InT, std::make_unsigned_t<OutT>>(v_x);
                }
                else {
                    if constexpr (std::is_unsigned_v<InT>) {
                        // Clamp to OutT's maximum before narrowing or widening
                        v_x = min<InT>(v_x, signed_out_max);
                    }
                    if constexpr (sizeof(OutT) > sizeof(InT)) {
                        v_x = signed_widen<std::make_signed_t<InT>, OutT>(v_x);
                    }
                    else if constexpr (sizeof(OutT) < sizeof(InT)) {
                        v_x = signed_narrow<std::make_signed_t<InT>, OutT>(v_x);
                    }
                    else {
                        // Nothing to be done
                    }
                }
                return v_x;
            });
    }
    return GraphEvalError::Success;
}

enum class InputKind : uint8_t
{
    Exact,
    Broadcast,
    Uniform,
};

struct ScalarInput
{
    InputKind kind;
    uint8_t const *data;
    size_t elt_size;

    // For broadcast inputs
    size_t rank;
    std::array<uint64_t, MAX_RANK> dims;
    std::array<uint64_t, MAX_RANK> strides;
    std::array<uint64_t, MAX_RANK> index;
    uint64_t row;
};

void fill_register(
    uint8_t *const p_out, uint8_t const *const p_x, size_t const elt_size,
    size_t const n_elts)
{
    auto const fill = [&]<dtype_t T>() {
        T value;
        std::memcpy(&value, p_x, sizeof(T));
        __m512i const v_value = set1<T>(value);
        for (size_t i = 0; i < n_elts * sizeof(T); i += VECTOR_WIDTH) {
            _mm512_storeu_si512(p_out + i, v_value);
        }
    };

    switch (elt_size) {
    case 1:
        fill.operator()<uint8_t>();
        break;
    case 2:
        fill.operator()<uint16_t>();
        break;
    case 4:
        fill.operator()<uint32_t>();
        break;
    case 8:
        fill.operator()<uint64_t>();
        break;
    default:
        MONAD_ABORT();
    }
}

void prepare_broadcast_input(
    ScalarInput &input, Shape const &in_shape, Shape const &out_shape)
{
    // TODO: try to merge this back into broadcast_to,
    // or remove broadcast_to since we don't use it anymore
    size_t const lead = out_shape.rank() - in_shape.rank();
    input.rank = 0;
    uint64_t stride = 1;
    for (size_t d = out_shape.rank(); d-- > 0;) {
        uint64_t const dim = out_shape.dimensions()[d];
        if (dim == 1) {
            continue;
        }
        bool const broadcast = d < lead || in_shape.dimensions()[d - lead] == 1;
        if (input.rank > 0 &&
            (input.strides[input.rank - 1] == 0) == broadcast) {
            input.dims[input.rank - 1] *= dim;
        }
        else {
            input.dims[input.rank] = dim;
            input.strides[input.rank] = broadcast ? 0 : stride;
            input.rank++;
        }
        if (!broadcast) {
            stride *= dim;
        }
    }

    // The first chunk will start at the first element
    input.index = {};
    input.row = 0;
}

template <typename E>
void broadcast_elements(
    uint8_t *const p_out, ScalarInput &input, size_t const n_elts)
{
    auto const *const src = as_elements<E>(input.data);
    E *const dst = reinterpret_cast<E *>(p_out);
    auto const &dims = input.dims;
    auto const &strides = input.strides;
    auto &index = input.index;
    uint64_t const inner_dim = dims[0];
    uint64_t const inner_stride = strides[0];
    size_t done = 0;
    while (done < n_elts) {
        uint64_t const offset = input.row + index[0] * inner_stride;
        auto const run = static_cast<size_t>(
            std::min<uint64_t>(inner_dim - index[0], n_elts - done));
        if (inner_stride != 0) {
            std::memcpy(dst + done, src + offset, run * sizeof(E));
        }
        else {
            std::fill_n(dst + done, run, E{src[offset]});
        }
        done += run;
        index[0] += run;
        if (index[0] < inner_dim) {
            break;
        }
        index[0] = 0;
        for (size_t d = 1; d < input.rank; d++) {
            input.row += strides[d];
            if (++index[d] < dims[d]) {
                break;
            }
            input.row -= dims[d] * strides[d];
            index[d] = 0;
        }
    }
}

void broadcast_block(
    uint8_t *const p_out, ScalarInput &input, size_t const n_elts)
{
    switch (input.elt_size) {
    case 1:
        return broadcast_elements<uint8_t>(p_out, input, n_elts);
    case 2:
        return broadcast_elements<uint16_t>(p_out, input, n_elts);
    case 4:
        return broadcast_elements<uint32_t>(p_out, input, n_elts);
    case 8:
        return broadcast_elements<uint64_t>(p_out, input, n_elts);
    default:
        MONAD_ABORT();
    }
}

constexpr register_id_t OUTPUT_REGISTER = MAX_SCALAR_REGISTERS;

using registers_t = std::array<uint8_t *, MAX_SCALAR_REGISTERS + 1>;
using register_dtypes_t = std::array<Dtype, MAX_SCALAR_REGISTERS + 1>;

template <ScalarFn Fn>
GraphEvalError eval_fn(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<Fn> const &params,
    std::array<register_id_t, FnArity<Fn>> const &input_regs,
    register_id_t output_reg);

template <>
GraphEvalError eval_fn<ScalarFn::Add>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Add> const &,
    std::array<register_id_t, FnArity<ScalarFn::Add>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return add_kernel<std::make_unsigned_t<T>>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Sub>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Sub> const &,
    std::array<register_id_t, FnArity<ScalarFn::Sub>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return sub_kernel<std::make_unsigned_t<T>>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Mul>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Mul> const &,
    std::array<register_id_t, FnArity<ScalarFn::Mul>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return mul_kernel<std::make_unsigned_t<T>>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Divc>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Divc> const &divisor,
    std::array<register_id_t, FnArity<ScalarFn::Divc>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [divisor, p_out, p_x, n_elts]<dtype_t T>() -> GraphEvalError {
            return divc_kernel<T>(divisor, p_out, p_x, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Div>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Div> const &,
    std::array<register_id_t, FnArity<ScalarFn::Div>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return qdiv_kernel<T>(0, p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Lt>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Lt> const &,
    std::array<register_id_t, FnArity<ScalarFn::Lt>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = Dtype::uint8;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return lt_kernel<T>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Le>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Le> const &,
    std::array<register_id_t, FnArity<ScalarFn::Le>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = Dtype::uint8;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return le_kernel<T>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Eq>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Eq> const &,
    std::array<register_id_t, FnArity<ScalarFn::Eq>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = Dtype::uint8;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return eq_kernel<std::make_unsigned_t<T>>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Where>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Where> const &,
    std::array<register_id_t, FnArity<ScalarFn::Where>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_cond = registers[input_regs[0]];
    auto const *const p_x = registers[input_regs[1]];
    auto const *const p_y = registers[input_regs[2]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[1]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype,
        [p_out, p_cond, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            auto const f = [](__mmask64 const mask,
                              __m512i const v_x,
                              __m512i const v_y) -> __m512i {
                if constexpr (sizeof(T) == 1) {
                    return _mm512_mask_blend_epi8(mask, v_y, v_x);
                }
                else if constexpr (sizeof(T) == 2) {
                    return _mm512_mask_blend_epi16(
                        static_cast<__mmask32>(mask), v_y, v_x);
                }
                else if constexpr (sizeof(T) == 4) {
                    return _mm512_mask_blend_epi32(
                        static_cast<__mmask16>(mask), v_y, v_x);
                }
                else if constexpr (sizeof(T) == 8) {
                    return _mm512_mask_blend_epi64(
                        static_cast<__mmask8>(mask), v_y, v_x);
                }
                else {
                    static_assert(false);
                }
            };
            // Only Where uses this format for now so there's not much gained by
            // abstracting this into a ternary_kernel
            constexpr size_t elts_per_vector = VECTOR_WIDTH / sizeof(T);
            // The cond tensor may have fewer bytes than the data tensors, so
            // reads have to be masked to avoid reading past the end
            constexpr __mmask64 cond_mask =
                elts_per_vector == 64 ? ~__mmask64{0}
                                      : (__mmask64{1} << elts_per_vector) - 1;
            size_t i = 0;
            for (; i + elts_per_vector <= n_elts; i += elts_per_vector) {
                // TODO: for wider dtypes, this does redundant cond loads
                __m512i const v_cond =
                    _mm512_maskz_loadu_epi8(cond_mask, p_cond + i);
                __mmask64 const mask = _mm512_test_epi8_mask(v_cond, v_cond);
                __m512i const v_x = _mm512_loadu_si512(p_x + i * sizeof(T));
                __m512i const v_y = _mm512_loadu_si512(p_y + i * sizeof(T));
                _mm512_storeu_si512(p_out + i * sizeof(T), f(mask, v_x, v_y));
            }
            if (i < n_elts) {
                size_t const remaining = n_elts - i;
                __mmask64 const data_mask =
                    _bzhi_u64(~uint64_t{0}, remaining * sizeof(T));
                __mmask64 const cond_mask = _bzhi_u64(~uint64_t{0}, remaining);
                __m512i const v_cond =
                    _mm512_maskz_loadu_epi8(cond_mask, p_cond + i);
                __mmask64 const mask = _mm512_test_epi8_mask(v_cond, v_cond);
                __m512i const v_x =
                    _mm512_maskz_loadu_epi8(data_mask, p_x + i * sizeof(T));
                __m512i const v_y =
                    _mm512_maskz_loadu_epi8(data_mask, p_y + i * sizeof(T));
                _mm512_storeu_si512(p_out + i * sizeof(T), f(mask, v_x, v_y));
            }
            return GraphEvalError::Success;
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Min>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Min> const &,
    std::array<register_id_t, FnArity<ScalarFn::Min>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return min_kernel<T>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Max>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::Max> const &,
    std::array<register_id_t, FnArity<ScalarFn::Max>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return max_kernel<T>(p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::Saturate>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes,
    FnParams<ScalarFn::Saturate> const &out_dtype,
    std::array<register_id_t, FnArity<ScalarFn::Saturate>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto *const p_out = registers[output_reg];

    auto const in_dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = out_dtype;
    return visit_dtype(
        in_dtype,
        [out_dtype, p_out, p_x, n_elts]<dtype_t InT>() -> GraphEvalError {
            return visit_dtype(
                out_dtype,
                [p_out, p_x, n_elts]<dtype_t OutT>() -> GraphEvalError {
                    return saturate_kernel<InT, OutT>(p_out, p_x, n_elts);
                });
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::QMul>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes,
    FnParams<ScalarFn::QMul> const &frac_bits,
    std::array<register_id_t, FnArity<ScalarFn::QMul>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype,
        [frac_bits, p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return qmul_kernel<T>(frac_bits, p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::QDiv>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes,
    FnParams<ScalarFn::QDiv> const &frac_bits,
    std::array<register_id_t, FnArity<ScalarFn::QDiv>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto const *const p_y = registers[input_regs[1]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype,
        [frac_bits, p_out, p_x, p_y, n_elts]<dtype_t T>() -> GraphEvalError {
            return qdiv_kernel<T>(frac_bits, p_out, p_x, p_y, n_elts);
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::QExp>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes,
    FnParams<ScalarFn::QExp> const &frac_bits,
    std::array<register_id_t, FnArity<ScalarFn::QExp>> const &input_regs,
    register_id_t output_reg)
{
    // TODO: look into vectorizing
    auto const *const p_x = registers[input_regs[0]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [frac_bits, p_out, p_x, n_elts]<dtype_t T>() -> GraphEvalError {
            for (size_t i = 0; i < n_elts; i++) {
                T x;
                std::memcpy(&x, p_x + i * sizeof(T), sizeof(T));
                auto const out = q_exp(x, frac_bits);
                std::memcpy(p_out + i * sizeof(T), &out, sizeof(T));
            }
            return GraphEvalError::Success;
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::QInvSqrt>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes,
    FnParams<ScalarFn::QInvSqrt> const &frac_bits,
    std::array<register_id_t, FnArity<ScalarFn::QInvSqrt>> const &input_regs,
    register_id_t output_reg)
{
    // TODO: look into vectorizing
    auto const *const p_x = registers[input_regs[0]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [frac_bits, p_out, p_x, n_elts]<dtype_t T>() -> GraphEvalError {
            for (size_t i = 0; i < n_elts; i++) {
                T x;
                std::memcpy(&x, p_x + i * sizeof(T), sizeof(T));
                if (MONAD_UNLIKELY(x == T{0})) {
                    return GraphEvalError::DivisionByZero;
                }
                if constexpr (std::is_signed_v<T>) {
                    if (MONAD_UNLIKELY(x < T{0})) {
                        return GraphEvalError::DomainError;
                    }
                }
                T const out = q_inv_sqrt(x, frac_bits);
                std::memcpy(p_out + i * sizeof(T), &out, sizeof(T));
            }
            return GraphEvalError::Success;
        });
}

template <>
GraphEvalError eval_fn<ScalarFn::ISqrt>(
    size_t n_elts, registers_t const &registers,
    register_dtypes_t &register_dtypes, FnParams<ScalarFn::ISqrt> const &,
    std::array<register_id_t, FnArity<ScalarFn::ISqrt>> const &input_regs,
    register_id_t output_reg)
{
    auto const *const p_x = registers[input_regs[0]];
    auto *const p_out = registers[output_reg];

    auto const dtype = register_dtypes[input_regs[0]];
    register_dtypes[output_reg] = dtype;
    return visit_dtype(
        dtype, [p_out, p_x, n_elts]<dtype_t T>() -> GraphEvalError {
            return isqrt_kernel<T>(p_out, p_x, n_elts);
        });
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

GraphEvalError eval_scalar(
    Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    ScalarRegisterFile &file, node_id_t out_id)
{
    auto const &output_type = graphcode.node_type(out_id);
    auto const &output_shape = output_type.shape();
    auto const output_size = output_shape.size();
    uint8_t *const output_ptr = graphcode.node_address_in_arena(out_id, arena);
    auto const first_block_size = std::min(output_size, SCALAR_BLOCK_SIZE);
    auto const n_blocks =
        (output_size + (SCALAR_BLOCK_SIZE - 1)) / SCALAR_BLOCK_SIZE;

    // Initialize the register file. Note additional register for the output
    registers_t registers;
    register_dtypes_t register_dtypes;
    for (size_t i = 0; i < MAX_SCALAR_REGISTERS; i++) {
        // Registers corresponding to exact inputs will have their pointer
        // overwritten later
        registers[i] = file.registers[i];
    }

    // Skip the Scalar node's output shape (fetched from graphcode)
    skip<Shape>(code);

    // Prepare node inputs: replicate size-1 inputs and compute broadcast
    // schedules
    std::array<ScalarInput, MAX_SCALAR_INPUTS> scalar_inputs;

    auto const n_inputs = take<uint8_t>(code);

    for (size_t i = 0; i < n_inputs; i++) {
        auto const input_id = take<node_id_t>(code);
        auto const &input_type = graphcode.node_type(input_id);
        uint8_t const *input_ptr = graphcode.node_address(input_id, arena);

        register_dtypes[i] = input_type.dtype();
        if (input_type.shape().size() == output_size) {
            scalar_inputs[i].kind = InputKind::Exact;
            scalar_inputs[i].data = input_ptr;
            scalar_inputs[i].elt_size = dtype_size(input_type.dtype());
        }
        else if (input_type.shape().size() == 1) {
            scalar_inputs[i].kind = InputKind::Uniform;
            // Uniform inputs are copied to a register once.
            uint8_t *const reg_data = registers[i];
            fill_register(
                reg_data,
                input_ptr,
                dtype_size(input_type.dtype()),
                first_block_size);
        }
        else {
            scalar_inputs[i].kind = InputKind::Broadcast;
            scalar_inputs[i].data = input_ptr;
            scalar_inputs[i].elt_size = dtype_size(input_type.dtype());
            auto const &input_shape = input_type.shape();
            prepare_broadcast_input(
                scalar_inputs[i], input_shape, output_shape);
        }
    }

    // Load constants into registers
    auto const n_constants = take<uint8_t>(code);
    for (size_t i = n_inputs; i < n_inputs + n_constants; i++) {
        auto const dtype = take<Dtype>(code);
        auto const elt_size = dtype_size(dtype);
        register_dtypes[i] = dtype;
        fill_register(registers[i], code, elt_size, first_block_size);
        code += elt_size;
    }

    auto const n_fns = take<uint8_t>(code);
    auto const *code_ptr = code;
    for (size_t block = 0; block < n_blocks; block++) {
        code_ptr = code;
        auto const block_size = std::min(
            SCALAR_BLOCK_SIZE, output_size - block * SCALAR_BLOCK_SIZE);

        registers[OUTPUT_REGISTER] =
            output_ptr +
            block * SCALAR_BLOCK_SIZE * dtype_size(output_type.dtype());
        for (size_t i = 0; i < n_inputs; i++) {
            switch (scalar_inputs[i].kind) {
            case InputKind::Exact: {
                // No need for broadcasting, set the register to point
                // at the current block. const_cast is justified here
                // as graphcode validation ensures inputs are never
                // written to.
                registers[i] =
                    const_cast<uint8_t *>(scalar_inputs[i].data) +
                    block * SCALAR_BLOCK_SIZE * scalar_inputs[i].elt_size;
                break;
            }
            case InputKind::Broadcast: {
                broadcast_block(registers[i], scalar_inputs[i], block_size);
                break;
            }
            case InputKind::Uniform:
                break;
            }
        }
        for (size_t i = 0; i < n_fns; i++) {
            auto const fn = take<ScalarFn>(code_ptr);
            auto result = visit_fn(fn, [&]<ScalarFn Fn>() -> GraphEvalError {
                FnParams<Fn> params = take<FnParams<Fn>>(code_ptr);
                std::array<register_id_t, FnArity<Fn>> input_regs;
                for (size_t j = 0; j < FnArity<Fn>; j++) {
                    input_regs[j] = take<register_id_t>(code_ptr);
                }
                register_id_t output_reg = i + 1 == n_fns
                                               ? OUTPUT_REGISTER
                                               : take<register_id_t>(code_ptr);
                return eval_fn<Fn>(
                    block_size,
                    registers,
                    register_dtypes,
                    params,
                    input_regs,
                    output_reg);
            });
            if (MONAD_UNLIKELY(result != GraphEvalError::Success)) {
                return result;
            }
        }
    }
    // Point the caller's code pointer to the end of the scalar region
    code = code_ptr;
    return GraphEvalError::Success;
}

MONAD_GRAPH_EVAL_NAMESPACE_END
