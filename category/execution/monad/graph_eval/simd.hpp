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


#include "category/core/assert.h"
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/types.hpp>

#include <cstdint>
#include <cstring>
#include <immintrin.h>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

constexpr size_t VECTOR_WIDTH = 64; // AVX512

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
    // TODO: for signed types, we require shift < bit_width(T)
    if constexpr (sizeof(T) == 1) {
        // There is no 8-bit vectorized shift, so we shift 16-bit blocks instead
        // and mask the upper bits of every byte.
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

MONAD_GRAPH_EVAL_NAMESPACE_END
