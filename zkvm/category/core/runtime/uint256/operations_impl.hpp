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

#include <category/core/assert.h>
#include <category/core/config.hpp>
#include <category/core/likely.h>
#include <category/core/runtime/bit.hpp>
#include <category/core/runtime/uint256/intrinsics.hpp>
#include <category/core/runtime/uint256/operations.hpp>
#include <category/core/runtime/uint256/portable.hpp>
#include <category/core/runtime/uint256/types.hpp>

#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>

// ZisK guest version of the whole 256-bit operations.
//
// On ZisK every executed instruction costs the same and the 256-bit
// precompiles are cheaper than multi-word software arithmetic, so these
// differ from the host's: comparisons that stop at the first deciding word, a
// one-word multiply, division through a verified executor hint, and modular
// arithmetic through arith256_mod. Constant evaluation cannot reach a
// precompile and takes a software path.

namespace monad::uint256::operations
{
    // Stop at the first nonzero word instead of combining all four.
    [[gnu::always_inline]] constexpr bool
    is_nonzero(words_t<4> const &x) noexcept
    {
        return x[0] != 0 || x[1] != 0 || x[2] != 0 || x[3] != 0;
    }

    // Stop at the first difference. Check the low word first because small
    // integers differ there.
    [[gnu::always_inline]] constexpr bool
    equal(words_t<4> const &x, words_t<4> const &y) noexcept
    {
        if (x[0] != y[0]) {
            return false;
        }
        if (x[1] != y[1]) {
            return false;
        }
        if (x[2] != y[2]) {
            return false;
        }
        return x[3] == y[3];
    }

    // Compare high words first, stopping at the first difference. Treat high
    // differences as unlikely to favor the common path to the low word.
    [[gnu::always_inline]] constexpr bool
    less(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
    {
        if (MONAD_UNLIKELY(lhs[3] != rhs[3])) {
            return lhs[3] < rhs[3];
        }
        if (MONAD_UNLIKELY(lhs[2] != rhs[2])) {
            return lhs[2] < rhs[2];
        }
        if (MONAD_UNLIKELY(lhs[1] != rhs[1])) {
            return lhs[1] < rhs[1];
        }
        return lhs[0] < rhs[0];
    }

    // Signed less-than, two's complement.
    [[gnu::always_inline]] constexpr bool
    slt(words_t<4> const &x, words_t<4> const &y) noexcept
    {
        auto const x_neg = x[3] >> 63;
        auto const y_neg = y[3] >> 63;
        // Skip the full comparison when the signs alone decide the result.
        if (x_neg != y_neg) {
            return x_neg != 0;
        }
        return less(x, y);
    }

    // The low 256 bits of the product.
    [[gnu::always_inline]] constexpr words_t<4>
    multiply(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
    {
        if !consteval {
            // Gas and fee operands often fit in 64 bits; multiply just their
            // low words and keep the full 128-bit product.
            if ((lhs[1] | lhs[2] | lhs[3] | rhs[1] | rhs[2] | rhs[3]) == 0) {
                uint64_t hi;
                uint64_t lo;
                intrinsics::mulx(lhs[0], rhs[0], hi, lo);
                return {lo, hi, 0, 0};
            }
        }
        return intrinsics::mul_truncating<4, 4, 4>(lhs, rhs);
    }

    // Checks an executor division hint: q * v + r == u over the full 512
    // bits, and r < v. For v != 0 the two conditions determine q and r, so a
    // hint that passes is the quotient and remainder. Halts otherwise.
    [[gnu::always_inline]] inline div_result<words_t<4>> verify_division_hint(
        words_t<4> const &u, words_t<4> const &v,
        uint64_t const (&qr)[8]) noexcept
    {
        alignas(8) uint64_t d[8]; // q * v + r, low half then high half
        intrinsics::arith256({qr, v.data(), qr + 4, d, d + 4});
        words_t<4> const q{qr[0], qr[1], qr[2], qr[3]};
        words_t<4> const r{qr[4], qr[5], qr[6], qr[7]};
        MONAD_ASSERT(
            intrinsics::equal32(d, u.data()) &&
            intrinsics::equal32(d + 4, intrinsics::zero_limbs));
        MONAD_ASSERT(less(r, v));
        return {.quot = q, .rem = r};
    }

    // 256-bit division, preferred over the multi-word template in
    // operations.hpp for four-word operands. Asserts that v is nonzero.
    [[gnu::always_inline]] constexpr div_result<words_t<4>>
    udivrem(words_t<4> const &u, words_t<4> const &v) noexcept
    {
        if consteval {
            return udivrem<4, 4>(u, v);
        }
        if (MONAD_UNLIKELY(!is_nonzero(v))) {
            // Takes the software path to its assertion.
            return udivrem<4, 4>(u, v);
        }
        uint64_t const v_high = v[1] | v[2] | v[3];
        // For v = 2^k, a shift and mask replace the division hint and its
        // verification. Check the low word first to quickly reject common
        // divisors with multiple set bits (e.g. decimal scales).
        if ((v[0] & (v[0] - 1)) == 0) {
            unsigned k = 256; // no single bit found
            if (v[0] != 0) {
                if (v_high == 0) {
                    k = static_cast<unsigned>(std::countr_zero(v[0]));
                }
            }
            else if (v[1] != 0) {
                if ((v[1] & (v[1] - 1)) == 0 && (v[2] | v[3]) == 0) {
                    k = 64 + static_cast<unsigned>(std::countr_zero(v[1]));
                }
            }
            else if (v[2] != 0) {
                if ((v[2] & (v[2] - 1)) == 0 && v[3] == 0) {
                    k = 128 + static_cast<unsigned>(std::countr_zero(v[2]));
                }
            }
            else if ((v[3] & (v[3] - 1)) == 0) {
                k = 192 + static_cast<unsigned>(std::countr_zero(v[3]));
            }
            if (k < 256) {
                words_t<4> const mask = subb(v, words_t<4>{1, 0, 0, 0}).value;
                return {
                    .quot = shift_right<false>(u, static_cast<uint8_t>(k), 0),
                    .rem = {
                        u[0] & mask[0],
                        u[1] & mask[1],
                        u[2] & mask[2],
                        u[3] & mask[3]}};
            }
        }
        // For 64-bit operands, use native division instead of the hint.
        if ((u[1] | u[2] | u[3] | v_high) == 0) {
            return {
                .quot = {u[0] / v[0], 0, 0, 0}, .rem = {u[0] % v[0], 0, 0, 0}};
        }
        // The hint reads the operands in place and lands in its own buffer,
        // which keeps x /= x correct.
        static_assert(alignof(words_t<4>) >= 8);
        alignas(8) uint64_t qr[8];
        intrinsics::division_hint(qr, u.data(), v.data());
        return verify_division_hint(u, v, qr);
    }

    // At run time a zero modulus gives zero, as EVM ADDMOD and MULMOD do.
    [[gnu::always_inline]] constexpr words_t<4> addmod(
        words_t<4> const &x, words_t<4> const &y,
        words_t<4> const &mod) noexcept
    {
        if consteval {
            words_t<5> sum;
            bool carry = false;
            for (size_t i = 0; i < 4; ++i) {
                auto const [si, ci] = portable::addc(x[i], y[i], carry);
                sum[i] = si;
                carry = ci;
            }
            sum[4] = carry;
            return udivrem(sum, mod).rem;
        }
        if (!is_nonzero(mod)) {
            return {0, 0, 0, 0};
        }
        // (x * 1 + y) % mod, which avoids even a software fast path's
        // multiword arithmetic.
        return intrinsics::arith256_mod(
            x.data(), intrinsics::one_limbs, y.data(), mod.data());
    }

    [[gnu::always_inline]] constexpr words_t<4> mulmod(
        words_t<4> const &u, words_t<4> const &v,
        words_t<4> const &mod) noexcept
    {
        if consteval {
            return udivrem(portable::mul_truncating<8, 4, 4>(u, v), mod).rem;
        }
        if (!is_nonzero(mod)) {
            return {0, 0, 0, 0};
        }
        return intrinsics::arith256_mod(
            u.data(), v.data(), intrinsics::zero_limbs, mod.data());
    }

    // The four words of the big-endian value in src.bytes, and back. Bytes is
    // a type of 32 bytes that holds nothing but its array member bytes. GCC
    // converts a whole 32-byte value through a stack temporary that it copies
    // by DMA; one word at a time, each word goes straight to or from its
    // register.
    template <typename Bytes>
    [[gnu::always_inline]] constexpr words_t<4>
    load_be(Bytes const &src) noexcept
    {
        static_assert(sizeof(Bytes) == 32 && sizeof(src.bytes) == 32);
        if consteval {
            auto const x = std::bit_cast<words_t<4>>(src);
            return {
                bit::byteswap(x[3]),
                bit::byteswap(x[2]),
                bit::byteswap(x[1]),
                bit::byteswap(x[0])};
        }
        // Word i is the big-endian word at byte 24 - 8i.
        uint64_t w[4];
        std::memcpy(&w[0], src.bytes + 24, sizeof(uint64_t));
        std::memcpy(&w[1], src.bytes + 16, sizeof(uint64_t));
        std::memcpy(&w[2], src.bytes + 8, sizeof(uint64_t));
        std::memcpy(&w[3], src.bytes, sizeof(uint64_t));
        return {
            bit::byteswap(w[0]),
            bit::byteswap(w[1]),
            bit::byteswap(w[2]),
            bit::byteswap(w[3])};
    }

    template <typename Bytes>
    [[gnu::always_inline]] constexpr Bytes
    store_be(words_t<4> const &x) noexcept
    {
        static_assert(sizeof(Bytes) == 32 && sizeof(Bytes::bytes) == 32);
        words_t<4> const be{
            bit::byteswap(x[3]),
            bit::byteswap(x[2]),
            bit::byteswap(x[1]),
            bit::byteswap(x[0])};
        if consteval {
            return std::bit_cast<Bytes>(be);
        }
        Bytes r;
        std::memcpy(r.bytes, &be[0], sizeof(uint64_t));
        std::memcpy(r.bytes + 8, &be[1], sizeof(uint64_t));
        std::memcpy(r.bytes + 16, &be[2], sizeof(uint64_t));
        std::memcpy(r.bytes + 24, &be[3], sizeof(uint64_t));
        return r;
    }
}
