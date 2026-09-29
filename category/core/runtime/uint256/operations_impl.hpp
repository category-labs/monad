// Copyright (C) 2025-26 Category Labs, Inc.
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

#pragma once

#include <category/core/config.hpp>
#include <category/core/runtime/bit.hpp>
#include <category/core/runtime/uint256/intrinsics.hpp>
#include <category/core/runtime/uint256/operations.hpp>
#include <category/core/runtime/uint256/portable.hpp>
#include <category/core/runtime/uint256/types.hpp>

#include <bit>
#include <cstddef>
#include <cstdint>

// The uint256_t operations whose best implementation depends on the platform,
// as functions over the four words. uint256.hpp calls them for every
// evaluation, constant ones included; a platform with a different cost model
// provides its own version of this header.

namespace monad::uint256::operations
{
    [[gnu::always_inline]] constexpr bool
    is_nonzero(words_t<4> const &x) noexcept
    {
        auto const w0 = intrinsics::force(x[0]);
        auto const w1 = intrinsics::force(x[1]);
        auto const w2 = intrinsics::force(x[2]);
        auto const w3 = intrinsics::force(x[3]);
        return intrinsics::force(w0 | w1) | intrinsics::force(w2 | w3);
    }

    [[gnu::always_inline]] constexpr bool
    equal(words_t<4> const &x, words_t<4> const &y) noexcept
    {
        auto const e0 = intrinsics::force(x[0] ^ y[0]);
        auto const e1 = intrinsics::force(x[1] ^ y[1]);
        auto const e2 = intrinsics::force(x[2] ^ y[2]);
        auto const e3 = intrinsics::force(x[3] ^ y[3]);
        return !(intrinsics::force(e0 | e1) | intrinsics::force(e2 | e3));
    }

    [[gnu::always_inline]] constexpr bool
    less(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
    {
        auto [diff, carry] = subb(lhs, rhs);
        // If we do not force the result here, clang replaces the sub/sbb
        // chain with a long series of comparisons and flag logic which is
        // worse
        intrinsics::keep_live(diff[1]);
        intrinsics::keep_live(diff[2]);
        intrinsics::keep_live(diff[3]);
        return carry;
    }

    // Signed less-than, two's complement.
    [[gnu::always_inline]] constexpr bool
    slt(words_t<4> const &x, words_t<4> const &y) noexcept
    {
        auto const x_neg = x[3] >> 63;
        auto const y_neg = y[3] >> 63;
        auto const diff = x_neg ^ y_neg;
        // branching on the sign bit will be mispredicted on
        // random data ~50% of the time. The branchless version does not add
        // much overhead so it is probably worth it
        return (~diff & less(x, y)) | (x_neg & ~y_neg);
    }

    // The low 256 bits of the product.
    [[gnu::always_inline]] constexpr words_t<4>
    multiply(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
    {
        return mul_truncating<4, 4, 4>(lhs, rhs);
    }

    [[gnu::always_inline]] constexpr words_t<4> addmod(
        words_t<4> const &x, words_t<4> const &y,
        words_t<4> const &mod) noexcept
    {
        // Fast path when mod >= 2^192 and x, y < 2*mod
        if (mod[3] && (x[3] <= mod[3]) && (y[3] <= mod[3])) {
            // x, y < 2 * mod
            auto const [x_sub, x_borrow] = subb(x, mod);
            words_t<4> const x_norm = x_borrow ? x : x_sub;

            auto const [y_sub, y_borrow] = subb(y, mod);
            words_t<4> const y_norm = y_borrow ? y : y_sub;

            auto [result, xy_carry] = addc(x_norm, y_norm);

            // x_norm + y_norm < 2 * mod
            auto const [rem, rem_borrow] = subb(result, mod);
            if (xy_carry || !rem_borrow) {
                // x_norm + y_norm >= mod
                result = rem;
            }
            return result;
        }
        words_t<5> sum;
        uint64_t carry = 0;
#pragma GCC unroll(4)
        for (size_t i = 0; i < 4; i++) {
            auto const [si, ci] = addc(x[i], y[i], carry);
            sum[i] = si;
            carry = ci;
        }
        sum[4] = carry;

        return udivrem(sum, mod).rem;
    }

    [[gnu::always_inline]] constexpr words_t<4> mulmod(
        words_t<4> const &u, words_t<4> const &v,
        words_t<4> const &mod) noexcept
    {
        return udivrem(mul_truncating<8, 4, 4>(u, v), mod).rem;
    }

    // The four words of the big-endian value in src.bytes, and back. Bytes is
    // a type of 32 bytes that holds nothing but its array member bytes.
    template <typename Bytes>
    [[gnu::always_inline]] constexpr words_t<4>
    load_be(Bytes const &src) noexcept
    {
        static_assert(sizeof(Bytes) == 32 && sizeof(src.bytes) == 32);
        auto const x = std::bit_cast<words_t<4>>(src);
        return {
            bit::byteswap(x[3]),
            bit::byteswap(x[2]),
            bit::byteswap(x[1]),
            bit::byteswap(x[0])};
    }

    template <typename Bytes>
    [[gnu::always_inline]] constexpr Bytes
    store_be(words_t<4> const &x) noexcept
    {
        static_assert(sizeof(Bytes) == 32 && sizeof(Bytes::bytes) == 32);
        return std::bit_cast<Bytes>(words_t<4>{
            bit::byteswap(x[3]),
            bit::byteswap(x[2]),
            bit::byteswap(x[1]),
            bit::byteswap(x[0])});
    }
}
