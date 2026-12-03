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
#include <category/core/runtime/uint256/long_division.hpp>
#include <category/core/runtime/uint256/portable.hpp>
#include <category/core/runtime/uint256/types.hpp>

#include <cstdint>
#include <immintrin.h>

#ifndef __AVX2__
    #error "Target architecture must support AVX2"
#endif

#ifndef __BMI2__
    #error "Target architecture must support BMI2 (for MULX)"
#endif

namespace monad::uint256::intrinsics
{
    [[gnu::always_inline]] constexpr void keep_live(uint64_t expr) noexcept
    {
        if !consteval {
            asm volatile("" : : "r"(expr));
        }
    }

    [[gnu::always_inline]] constexpr uint64_t force(uint64_t expr) noexcept
    {
        if !consteval {
            asm("" : "+r"(expr));
        }
        return expr;
    }

    [[gnu::always_inline]]
    inline result_with_carry<uint64_t>
    addc(uint64_t const lhs, uint64_t const rhs, bool const carry_in) noexcept
    {
        static_assert(sizeof(unsigned long long) == sizeof(uint64_t));
        unsigned long long carry_out = 0;
        uint64_t const sum_carry =
            __builtin_addcll(lhs, rhs, carry_in, &carry_out);
        return result_with_carry{
            .value = sum_carry, .carry = static_cast<bool>(carry_out)};
    }

    [[gnu::always_inline]] inline result_with_carry<uint64_t>
    subb(uint64_t const lhs, uint64_t const rhs, bool const borrow_in) noexcept
    {
        static_assert(sizeof(unsigned long long) == sizeof(uint64_t));
        unsigned long long borrow_out = 0;
        uint64_t const sub_borrow =
            __builtin_subcll(lhs, rhs, borrow_in, &borrow_out);
        return result_with_carry{
            .value = sub_borrow, .carry = static_cast<bool>(borrow_out)};
    }

    [[gnu::always_inline]]
    inline uint64_t
    shld(uint64_t high, uint64_t const low, uint8_t const shift) noexcept
    {
        asm("shldq %[shift], %[low], %[high]"
            : [high] "+r"(high)
            : [low] "r"(low), [shift] "c"(shift)
            : "cc");
        return high;
    }

    [[gnu::always_inline]]
    inline uint64_t
    shrd(uint64_t const high, uint64_t low, uint8_t const shift) noexcept
    {
        asm("shrdq %[shift], %[high], %[low]"
            : [low] "+r"(low)
            : [high] "r"(high), [shift] "c"(shift)
            : "cc");
        return low;
    }

    [[gnu::always_inline]]
    inline div_result<uint64_t>
    div(uint64_t u_hi, uint64_t u_lo, uint64_t const v) noexcept
    {
        asm("div %[v]" : "+d"(u_hi), "+a"(u_lo) : [v] "r"(v));
        return {.quot = u_lo, .rem = u_hi};
    }

    [[gnu::always_inline]]
    inline void mulx(
        uint64_t const x, uint64_t const y, uint64_t &r_hi,
        uint64_t &r_lo) noexcept
    {
        /*
        uint64_t hi;
        uint64_t lo;
        */
        asm("mulx %[x], %[lo], %[hi]"
            : [hi] "=r"(r_hi), [lo] "=r"(r_lo)
            : [x] "r"(x), [y] "d"(y));
    }

    [[gnu::always_inline]]
    inline void adc_3(
        uint64_t x_2, uint64_t x_1, uint64_t x_0, uint64_t const y_1,
        uint64_t const y_0, uint64_t &r_2, uint64_t &r_1,
        uint64_t &r_0) noexcept
    {
        asm("addq %[y_0], %[x_0]\n"
            "adcq %[y_1], %[x_1]\n"
            "adcq $0, %[x_2]"
            : [x_0] "+r"(x_0), [x_1] "+r"(x_1), [x_2] "+r"(x_2)
            : [y_0] "r"(y_0), [y_1] "r"(y_1)
            : "cc");
        r_2 = x_2;
        r_1 = x_1;
        r_0 = x_0;
    }

    [[gnu::always_inline]]
    inline void adc_2(
        uint64_t x_1, uint64_t x_0, uint64_t const y_0, uint64_t &r_1,
        uint64_t &r_0) noexcept
    {
        asm("addq %[y_0], %[x_0]\n"
            "adcq $0, %[x_1]"
            : [x_0] "+r"(x_0), [x_1] "+r"(x_1)
            : [y_0] "r"(y_0)
            : "cc");
        r_1 = x_1;
        r_0 = x_0;
    }

    [[gnu::always_inline]]
    inline void adc_2(
        uint64_t x_1, uint64_t x_0, uint64_t const y_1, uint64_t const y_0,
        uint64_t &r_1, uint64_t &r_0) noexcept
    {
        asm("addq %[y_0], %[x_0]\n"
            "adcq %[y_1], %[x_1]"
            : [x_0] "+r"(x_0), [x_1] "+r"(x_1)
            : [y_0] "r"(y_0), [y_1] "r"(y_1)
            : "cc");
        r_1 = x_1;
        r_0 = x_0;
    }

    template <size_t I, size_t R, size_t M>
    [[gnu::always_inline]]
    inline void mul_line_recur(
        words_t<M> const &x, uint64_t const y, words_t<R> &__restrict__ result,
        uint64_t carry) noexcept
    {
        if constexpr (I < std::min(R, M)) {
            if constexpr (I + 1 < R) {
                uint64_t hi;
                uint64_t lo;
                mulx(x[I], y, hi, lo);
                adc_2(
                    // Input 1
                    hi,
                    lo,
                    // Input 2
                    carry,
                    // Output
                    carry,
                    result[I]);
                mul_line_recur<I + 1, R, M>(x, y, result, carry);
            }
            else {
                result[I] = y * x[I] + carry;
            }
        }
        else if constexpr (M < R) {
            result[M] = carry;
        }
    }

    // result[0 .. min(M + 1, R)) = y * x[0 .. M)
    template <size_t R, size_t M>
    [[gnu::always_inline]]
    inline void mul_line(
        words_t<M> const &x, uint64_t const y,
        words_t<R> &__restrict__ result) noexcept
    {
        uint64_t carry;
        mulx(y, x[0], carry, result[0]);

        mul_line_recur<1, R, M>(x, y, result, carry);
    }

    template <size_t J, size_t I, size_t R, size_t M>
    [[gnu::always_inline]]
    inline void mul_add_line_recur(
        words_t<M> const &x, uint64_t const y_i,
        words_t<R> &__restrict__ result, uint64_t c_hi, uint64_t c_lo) noexcept
    {
        if constexpr (J + 1 < M && I + J < R) {
            if constexpr (I + J + 2 < R) {
                // We need c_lo, c_hi
                uint64_t hi;
                uint64_t lo;
                mulx(x[J + 1], y_i, hi, lo);
                adc_3(
                    // Input 1
                    hi,
                    lo,
                    result[I + J],
                    // Input 2
                    c_hi,
                    c_lo,
                    // Result
                    c_hi,
                    c_lo,
                    result[I + J]);
            }
            else if constexpr (I + J + 1 < R) {
                // We only need c_lo
                uint64_t const lo = x[J + 1] * y_i;
                adc_2(
                    // Input 1
                    lo,
                    result[I + J],
                    // Input 2
                    c_hi,
                    c_lo,
                    // Output
                    c_lo,
                    result[I + J]);
            }
            else {
                // We're done, we don't need subsequent results
                result[I + J] += c_lo;
            }
            mul_add_line_recur<J + 1, I, R, M>(x, y_i, result, c_hi, c_lo);
        }
        else {
            if constexpr (I + M < R) {

                adc_2(
                    // Input 1
                    c_hi,
                    c_lo,
                    // Input 2
                    result[I + M - 1],
                    // Output
                    result[I + M],
                    result[I + M - 1]);
            }
            else if constexpr (I + M < R + 1) {
                result[I + M - 1] += c_lo;
            }
        }
    }

    // result[i .. min(i + M + 1, R)) += y_i * x[0 .. M)
    template <size_t I, size_t R, size_t M>
    [[gnu::always_inline]]
    inline void mul_add_line(
        words_t<M> const &x, uint64_t const y_i,
        words_t<R> &__restrict__ result) noexcept
    {
        // A naive implementation would use a single carry variable. However
        // this means on every iteration we compute
        //     result[i+j] = result[i+j] + prod_lo + carry
        // which needs to propagate two carry bits. This causes a slew of
        // setb/xor/movxz instructions to be inserted.
        // Instead, we widen the carry and skew the loop so that every iteration
        // computes
        //     result[i+j] = result[i+j] + c_lo
        //     c_lo = prod_lo + c_hi (+ carry)
        //     c_hi = prod_hi (+ carry)
        uint64_t c_hi;
        uint64_t c_lo;

        if constexpr (I + 1 < R) {
            mulx(x[0], y_i, c_hi, c_lo);
        }
        else {
            c_hi = 0;
            c_lo = x[0] * y_i;
        }
        mul_add_line_recur<0, I, R, M>(x, y_i, result, c_hi, c_lo);
    }

    template <size_t I, size_t R, size_t M, size_t N>
    [[gnu::always_inline]]
    inline void truncating_mul_recur(
        words_t<M> const &x, words_t<N> const &y,
        words_t<R> &__restrict__ result) noexcept
    {
        if constexpr (I < N) {
            mul_add_line<I, R, M>(x, y[I], result);
            truncating_mul_recur<I + 1, R, M>(x, y, result);
        }
    }

    template <size_t R, size_t M, size_t N>
    [[gnu::always_inline]]
    inline words_t<R>
    truncating_mul(words_t<M> const &x, words_t<N> const &y) noexcept
        requires(0 < R && 0 < M && 0 < N && R <= M + N)
    {
        words_t<R> result;
        mul_line<R>(x, y[0], result);
        truncating_mul_recur<1, R, M, N>(x, y, result);
        return result;
    }

    // ---- Whole 256-bit operations ----
    //
    // The uint256_t operations whose best implementation depends on the
    // platform. uint256.hpp calls them for every evaluation, constant ones
    // included; a platform with a different cost model provides its own
    // version of this header.

    namespace detail
    {
        // The word-level intrinsics above, usable in constant expressions.
        [[gnu::always_inline]] constexpr result_with_carry<uint64_t> addc(
            uint64_t const lhs, uint64_t const rhs,
            bool const carry_in) noexcept
        {
            if consteval {
                return portable::addc(lhs, rhs, carry_in);
            }
            else {
                return intrinsics::addc(lhs, rhs, carry_in);
            }
        }

        [[gnu::always_inline]] constexpr result_with_carry<uint64_t> subb(
            uint64_t const lhs, uint64_t const rhs,
            bool const borrow_in) noexcept
        {
            if consteval {
                return portable::subb(lhs, rhs, borrow_in);
            }
            else {
                return intrinsics::subb(lhs, rhs, borrow_in);
            }
        }

        [[gnu::always_inline]] constexpr uint64_t shld(
            uint64_t const high, uint64_t const low,
            uint8_t const shift) noexcept
        {
            if consteval {
                return portable::shld(high, low, shift);
            }
            else {
                return intrinsics::shld(high, low, shift);
            }
        }

        [[gnu::always_inline]] constexpr uint64_t shrd(
            uint64_t const high, uint64_t const low,
            uint8_t const shift) noexcept
        {
            if consteval {
                return portable::shrd(high, low, shift);
            }
            else {
                return intrinsics::shrd(high, low, shift);
            }
        }

        [[gnu::always_inline]] constexpr div_result<uint64_t>
        div(uint64_t const u_hi, uint64_t const u_lo, uint64_t const v) noexcept
        {
            MONAD_DEBUG_ASSERT(u_hi < v);
            if consteval {
                return portable::div(u_hi, u_lo, v);
            }
            else {
                return intrinsics::div(u_hi, u_lo, v);
            }
        }

        // The primitives long_division.hpp is instantiated with.
        struct word_ops
        {
            [[gnu::always_inline]] static constexpr div_result<uint64_t>
            div(uint64_t const u_hi, uint64_t const u_lo,
                uint64_t const v) noexcept
            {
                return detail::div(u_hi, u_lo, v);
            }

            [[gnu::always_inline]] static constexpr uint64_t shld(
                uint64_t const high, uint64_t const low,
                uint8_t const shift) noexcept
            {
                return detail::shld(high, low, shift);
            }

            [[gnu::always_inline]] static constexpr uint64_t shrd(
                uint64_t const high, uint64_t const low,
                uint8_t const shift) noexcept
            {
                return detail::shrd(high, low, shift);
            }
        };

        [[gnu::always_inline]] constexpr result_with_carry<words_t<4>>
        addc(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
        {
            auto const [w0, c0] = addc(lhs[0], rhs[0], false);
            auto const [w1, c1] = addc(lhs[1], rhs[1], c0);
            auto const [w2, c2] = addc(lhs[2], rhs[2], c1);
            auto const [w3, c3] = addc(lhs[3], rhs[3], c2);
            return {.value = {w0, w1, w2, w3}, .carry = c3};
        }

        [[gnu::always_inline]] constexpr result_with_carry<words_t<4>>
        subb(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
        {
            auto const [w0, b0] = subb(lhs[0], rhs[0], false);
            auto const [w1, b1] = subb(lhs[1], rhs[1], b0);
            auto const [w2, b2] = subb(lhs[2], rhs[2], b1);
            auto const [w3, b3] = subb(lhs[3], rhs[3], b2);
            return {.value = {w0, w1, w2, w3}, .carry = b3};
        }
    }

    [[gnu::always_inline]] constexpr bool
    is_nonzero(words_t<4> const &x) noexcept
    {
        auto const w0 = force(x[0]);
        auto const w1 = force(x[1]);
        auto const w2 = force(x[2]);
        auto const w3 = force(x[3]);
        return force(w0 | w1) | force(w2 | w3);
    }

    [[gnu::always_inline]] constexpr bool
    equal(words_t<4> const &x, words_t<4> const &y) noexcept
    {
        auto const e0 = force(x[0] ^ y[0]);
        auto const e1 = force(x[1] ^ y[1]);
        auto const e2 = force(x[2] ^ y[2]);
        auto const e3 = force(x[3] ^ y[3]);
        return !(force(e0 | e1) | force(e2 | e3));
    }

    [[gnu::always_inline]] constexpr bool
    less(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
    {
        auto const [diff, carry] = detail::subb(lhs, rhs);
        // If we do not force the result here, clang replaces the sub/sbb
        // chain with a long series of comparisons and flag logic which is
        // worse
        keep_live(diff[1]);
        keep_live(diff[2]);
        keep_live(diff[3]);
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

    [[gnu::always_inline]] constexpr words_t<4>
    shift_left(words_t<4> const &x, uint8_t shift) noexcept
    {
        using detail::shld;
        if (shift < 128) {
            if (shift < 64) {
                return {
                    x[0] << shift,
                    shld(x[1], x[0], shift),
                    shld(x[2], x[1], shift),
                    shld(x[3], x[2], shift),
                };
            }
            else {
                shift &= 63;
                return {
                    0,
                    x[0] << shift,
                    shld(x[1], x[0], shift),
                    shld(x[2], x[1], shift),
                };
            }
        }
        else {
            if (shift < 192) {
                shift &= 127;
                return {
                    0,
                    0,
                    x[0] << shift,
                    shld(x[1], x[0], shift),
                };
            }
            else {
                shift &= 63;
                return {0, 0, 0, x[0] << shift};
            }
        }
    }

    // `fill` is the word shifted in from the top: all ones for an arithmetic
    // shift of a negative value, zero otherwise.
    template <bool arithmetic>
    [[gnu::always_inline]] constexpr words_t<4> shift_right(
        words_t<4> const &x, uint8_t shift, uint64_t const fill) noexcept
    {
        using detail::shrd;
        uint64_t tail;
        if constexpr (arithmetic) {
            tail = shrd(fill, x[3], shift & 63);
        }
        else {
            tail = x[3] >> (shift & 63);
        }
        if (shift < 128) {
            if (shift < 64) {
                return {
                    shrd(x[1], x[0], shift),
                    shrd(x[2], x[1], shift),
                    shrd(x[3], x[2], shift),
                    tail,
                };
            }
            else {
                shift &= 63;
                return {
                    shrd(x[2], x[1], shift),
                    shrd(x[3], x[2], shift),
                    tail,
                    fill};
            }
        }
        else {
            if (shift < 192) {
                shift &= 127;
                return {shrd(x[3], x[2], shift), tail, fill, fill};
            }
            else {
                shift &= 63;
                return {tail, fill, fill, fill};
            }
        }
    }

    // The low 256 bits of the product.
    [[gnu::always_inline]] constexpr words_t<4>
    multiply(words_t<4> const &lhs, words_t<4> const &rhs) noexcept
    {
        if consteval {
            return portable::truncating_mul<4, 4, 4>(lhs, rhs);
        }
        else {
            return intrinsics::truncating_mul<4, 4, 4>(lhs, rhs);
        }
    }

    // Multi-word division. Asserts that v is nonzero.
    template <size_t M, size_t N>
    [[gnu::always_inline]] constexpr div_result<words_t<M>, words_t<N>>
    udivrem(words_t<M> const &u, words_t<N> const &v) noexcept
    {
        return long_division::udivrem<detail::word_ops>(u, v);
    }

    constexpr words_t<4> addmod(
        words_t<4> const &x, words_t<4> const &y,
        words_t<4> const &mod) noexcept
    {
        // Fast path when mod >= 2^192 and x, y < 2*mod
        if (mod[3] && (x[3] <= mod[3]) && (y[3] <= mod[3])) {
            // x, y < 2 * mod
            auto const [x_sub, x_borrow] = detail::subb(x, mod);
            words_t<4> const x_norm = x_borrow ? x : x_sub;

            auto const [y_sub, y_borrow] = detail::subb(y, mod);
            words_t<4> const y_norm = y_borrow ? y : y_sub;

            auto [result, xy_carry] = detail::addc(x_norm, y_norm);

            // x_norm + y_norm < 2 * mod
            auto const [rem, rem_borrow] = detail::subb(result, mod);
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
            auto const [si, ci] = detail::addc(x[i], y[i], carry);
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
        words_t<8> prod;
        if consteval {
            prod = portable::truncating_mul<8, 4, 4>(u, v);
        }
        else {
            prod = intrinsics::truncating_mul<8, 4, 4>(u, v);
        }
        return udivrem(prod, mod).rem;
    }

}
