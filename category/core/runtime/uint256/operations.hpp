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
#include <category/core/likely.h>
#include <category/core/runtime/uint256/intrinsics.hpp>
#include <category/core/runtime/uint256/portable.hpp>
#include <category/core/runtime/uint256/types.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>

// Multi-word operations shared by every platform, built on the word-level
// intrinsics. The 256-bit operations whose best implementation depends on the
// platform are in operations_optimized.hpp.

namespace monad::uint256::operations
{

#define MONAD_UINT256_DISPATCH(...)                                            \
    if consteval {                                                             \
        return portable::__VA_ARGS__;                                          \
    }                                                                          \
    else {                                                                     \
        return intrinsics::__VA_ARGS__;                                        \
    }

    [[gnu::always_inline]] constexpr result_with_carry<uint64_t>
    addc(uint64_t const lhs, uint64_t const rhs, bool const carry_in) noexcept
    {
        MONAD_UINT256_DISPATCH(addc(lhs, rhs, carry_in))
    }

    [[gnu::always_inline]] constexpr result_with_carry<uint64_t>
    subb(uint64_t const lhs, uint64_t const rhs, bool const borrow_in) noexcept
    {
        MONAD_UINT256_DISPATCH(subb(lhs, rhs, borrow_in))
    }

    [[gnu::always_inline]] constexpr uint64_t
    shld(uint64_t const high, uint64_t const low, uint8_t const shift) noexcept
    {
        MONAD_UINT256_DISPATCH(shld(high, low, shift))
    }

    [[gnu::always_inline]] constexpr uint64_t
    shrd(uint64_t const high, uint64_t const low, uint8_t const shift) noexcept
    {
        MONAD_UINT256_DISPATCH(shrd(high, low, shift))
    }

    [[gnu::always_inline]] constexpr div_result<uint64_t>
    div(uint64_t const u_hi, uint64_t const u_lo, uint64_t const v) noexcept
    {
        MONAD_DEBUG_ASSERT(u_hi < v);
        MONAD_UINT256_DISPATCH(div(u_hi, u_lo, v))
    }

    [[gnu::always_inline]]
    constexpr void mulx(
        uint64_t const x, uint64_t const y, uint64_t &r_hi,
        uint64_t &r_lo) noexcept
    {
        MONAD_UINT256_DISPATCH(mulx(x, y, r_hi, r_lo))
    }

    /**
     * Truncating multi-word multiplication. Multiply a M-word number by a
     * N-word number, discarding the M+N-R higher words. When R = M+N, this
     * corresponds to full precision multiplication
     */
    template <size_t R, size_t M, size_t N>
    MONAD_NO_VECTORIZE [[gnu::always_inline]]
    constexpr words_t<R>
    mul_truncating(words_t<M> const &x, words_t<N> const &y) noexcept
        requires(0 < R && 0 < M && 0 < N && R <= M + N)
    {
        MONAD_UINT256_DISPATCH(mul_truncating<R, M, N>(x, y))
    }

#undef MONAD_UINT256_DISPATCH

    // ---- 256-bit shifts ----

    // The high word of (high:low) << shift, and the low word of
    // (high:low) >> shift. Without a native double shift the caller
    // guarantees 0 < shift < 64, which leaves two plain shifts and an OR.
    [[gnu::always_inline]] constexpr uint64_t shl_merge(
        uint64_t const high, uint64_t const low, uint8_t const shift) noexcept
    {
        if constexpr (intrinsics::native_double_shift) {
            return shld(high, low, shift);
        }
        else {
            return (high << shift) | (low >> (64 - shift));
        }
    }

    [[gnu::always_inline]] constexpr uint64_t shr_merge(
        uint64_t const high, uint64_t const low, uint8_t const shift) noexcept
    {
        if constexpr (intrinsics::native_double_shift) {
            return shrd(high, low, shift);
        }
        else {
            return (low >> shift) | (high << (64 - shift));
        }
    }

    // `shift` is below 256. Whole-word shifts take their own path only where
    // the merges above cannot take a shift of zero.
    [[gnu::always_inline]] constexpr words_t<4>
    shift_left(words_t<4> const &x, uint8_t shift) noexcept
    {
        if (shift < 128) {
            if (shift < 64) {
                if constexpr (!intrinsics::native_double_shift) {
                    if ((shift & 63) == 0) {
                        return x;
                    }
                }
                return {
                    x[0] << shift,
                    shl_merge(x[1], x[0], shift),
                    shl_merge(x[2], x[1], shift),
                    shl_merge(x[3], x[2], shift),
                };
            }
            else {
                if constexpr (!intrinsics::native_double_shift) {
                    if ((shift & 63) == 0) {
                        return {0, x[0], x[1], x[2]};
                    }
                }
                shift &= 63;
                return {
                    0,
                    x[0] << shift,
                    shl_merge(x[1], x[0], shift),
                    shl_merge(x[2], x[1], shift),
                };
            }
        }
        else {
            if (shift < 192) {
                if constexpr (!intrinsics::native_double_shift) {
                    if ((shift & 63) == 0) {
                        return {0, 0, x[0], x[1]};
                    }
                }
                shift &= 127;
                return {
                    0,
                    0,
                    x[0] << shift,
                    shl_merge(x[1], x[0], shift),
                };
            }
            else {
                shift &= 63;
                return {0, 0, 0, x[0] << shift};
            }
        }
    }

    // `shift` is below 256. `fill` is the word shifted in from the top: all
    // ones for an arithmetic shift of a negative value, zero otherwise.
    template <bool arithmetic>
    [[gnu::always_inline]] constexpr words_t<4> shift_right(
        words_t<4> const &x, uint8_t shift, uint64_t const fill) noexcept
    {
        uint64_t tail;
        if constexpr (!arithmetic) {
            tail = x[3] >> (shift & 63);
        }
        else {
            tail = static_cast<uint64_t>(
                static_cast<int64_t>(x[3]) >> (shift & 63));
        }
        if (shift < 128) {
            if (shift < 64) {
                if constexpr (!intrinsics::native_double_shift) {
                    if ((shift & 63) == 0) {
                        return x;
                    }
                }
                return {
                    shr_merge(x[1], x[0], shift),
                    shr_merge(x[2], x[1], shift),
                    shr_merge(x[3], x[2], shift),
                    tail,
                };
            }
            else {
                if constexpr (!intrinsics::native_double_shift) {
                    if ((shift & 63) == 0) {
                        return {x[1], x[2], x[3], fill};
                    }
                }
                shift &= 63;
                return {
                    shr_merge(x[2], x[1], shift),
                    shr_merge(x[3], x[2], shift),
                    tail,
                    fill};
            }
        }
        else {
            if (shift < 192) {
                if constexpr (!intrinsics::native_double_shift) {
                    if ((shift & 63) == 0) {
                        return {x[2], x[3], fill, fill};
                    }
                }
                shift &= 127;
                return {shr_merge(x[3], x[2], shift), tail, fill, fill};
            }
            else {
                shift &= 63;
                return {tail, fill, fill, fill};
            }
        }
    }

    /**
     * Multi-word subtraction keeping only the R lowest result words. The carry
     * flag holds the borrow out of word R - 1.
     */
    template <size_t R, size_t M, size_t N>
    [[gnu::always_inline]]
    constexpr result_with_carry<words_t<R>>
    subb_truncating(words_t<M> const &lhs, words_t<N> const &rhs) noexcept
        requires(R <= std::min(M, N))
    {
        words_t<R> result;
        bool borrow = false;
#pragma GCC unroll(R)
        for (size_t i = 0; i < R; i++) {
            auto [wi, bi] = subb(lhs[i], rhs[i], borrow);
            result[i] = wi;
            borrow = bi;
        }
        return {.value = result, .carry = borrow};
    }

    template <size_t M>
    [[gnu::always_inline]]
    constexpr result_with_carry<words_t<M>>
    subb(words_t<M> const &lhs, words_t<M> const &rhs) noexcept
    {
        return subb_truncating<M>(lhs, rhs);
    }

    template <size_t N>
    [[gnu::always_inline]]
    constexpr result_with_carry<words_t<N>>
    addc(words_t<N> const &lhs, words_t<N> const &rhs) noexcept
    {
        words_t<N> result;
        bool carry = false;
#pragma GCC unroll(N)
        for (size_t i = 0; i < N; i++) {
            auto [wi, bi] = addc(lhs[i], rhs[i], carry);
            result[i] = wi;
            carry = bi;
        }
        return {.value = result, .carry = carry};
    }

    // ---- Multi-word unsigned division ----

    template <size_t N>
    [[gnu::always_inline]] constexpr uint32_t
    count_significant_words(std::array<uint64_t, N> const &x) noexcept
    {
        // Clang emits an indexed residual loop when forced to unroll this loop.
#if !defined(__clang__)
    #pragma GCC unroll(N)
#endif
        for (size_t i = N; i > 0; --i) {
            if (x[i - 1] != 0) {
                return static_cast<uint32_t>(i);
            }
        }
        return 0;
    }

    [[gnu::always_inline]]
    constexpr uint64_t
    long_div(size_t m, uint64_t const *u, uint64_t v, uint64_t *quot)
    {
        MONAD_DEBUG_ASSERT(m);
        MONAD_DEBUG_ASSERT(v);
        auto r = div(0, u[m - 1], v);
        quot[m - 1] = r.quot;
        for (int i = static_cast<int>(m - 2); i >= 0; i--) {
            auto const ix = static_cast<size_t>(i);
            r = div(r.rem, u[ix], v);
            quot[ix] = r.quot;
        }
        return r.rem;
    }

    constexpr void knuth_div(
        size_t m, uint64_t *u, size_t n, uint64_t const *v, uint64_t *quot)
    {
        using u128 = unsigned __int128;
        using i128 = __int128;
        constexpr size_t BASE_SHIFT = 64;

        MONAD_DEBUG_ASSERT(m >= n);
        MONAD_DEBUG_ASSERT(n > 1);
        MONAD_DEBUG_ASSERT(v[n - 1] & (uint64_t{1} << 63));

        for (int i = static_cast<int>(m - n); i >= 0; i--) {
            auto const ix = static_cast<size_t>(i);
            u128 q_hat;
            // We diverge from the algorithms in Knuth AOCP and Hacker's Delight
            // as we need to check for potential division overflow before
            // dividing.

            // u[ix + n] > v[n-1] is never the case:
            // 1. In the first iteration, u[ix + n] is always the extra
            // numerator word used to fit the normalization shift and therefore
            // it is either 0 (if shift = 0) or strictly less than v[n-1]
            // 2. In subsequent iterations, (u[ix+n .. ix]) is the
            // remainder of division by (v[n-1 .. 0]), whence u[ix+n] <= v[n-1]
            MONAD_DEBUG_ASSERT(u[ix + n] <= v[n - 1]);
            if (MONAD_UNLIKELY(u[ix + n] == v[n - 1])) {
                q_hat = ~uint64_t{0};

                // In this branch q_hat = BASE - 1 where BASE = 2^64.
                // We claim q_hat - 1 <= q <= q_hat, so at most one quotient
                // correction can be necessary and we may skip the
                // pre-adjustment phase.
                //
                // Let U = u[ix+n .. ix], V = v[n-1 .. 0], a = v[n-1] = u[ix+n]
                // The upper bound q <= q_hat is immediate because q_hat is the
                // maximal digit.
                // For the lower bound, suppose q <= q_hat - 2. Since q is the
                // quotient digit, we have
                //   q * V <= U < (q + 1) * V.
                // Hence
                //   U < (q + 1) * V <= (q_hat - 1) * V = (BASE - 2) * V.
                // It remains to show (BASE - 2) * V <= U. For this, note that
                //   U >= a * BASE^n
                // because the top digit of U is a, and
                //   V <= (a + 1) * BASE^(n-1) - 1
                // because the top digit of V is a. Using a >= BASE/2 (which is
                // equivalent to Knuth's normalization condition
                // a >= floor(BASE/2) in the case where BASE is even), we get
                //   (BASE - 2) * (a + 1) = BASE*a - 2*a + BASE - 2
                //                        <= BASE * a - 2 * (BASE/2) + BASE - 2
                //                        <= BASE * a,
                // hence
                //   (BASE - 2) * V <= (BASE - 2)*(a + 1)*BASE^(n-1)-(BASE - 2)
                //                  <= BASE * a * BASE^(n-1) - (BASE - 2)
                //                  <= a * BASE^n
                //                  <= U.
                // Contradiction. Therefore q_hat - 1 <= q <= q_hat, so only one
                // correction can be necessary.
            }
            else {
                auto [q_hat0, r_hat0] = div(u[ix + n], u[ix + n - 1], v[n - 1]);
                if (q_hat0 == 0) {
                    continue;
                }

                q_hat = q_hat0;
                u128 const r_hat = r_hat0;

                if (q_hat * v[n - 2] > (r_hat << BASE_SHIFT) + u[ix + n - 2]) {
                    q_hat--;
                }
            }

            // u[ix+n .. ix] -= q_hat * v[n .. 0]
            u128 t = 0;
            u128 k = 0;
            for (size_t j = 0; j < n; j++) {
                u128 const prod = q_hat * v[j];
                t = u[j + ix] - k - (prod & 0xffffffffffffffff);
                u[j + ix] = static_cast<uint64_t>(t);
                k = (prod >> 64) -
                    static_cast<u128>(static_cast<i128>(t) >> 64);
            }
            t = u[ix + n] - k;
            u[ix + n] = static_cast<uint64_t>(t);

            // Our estimate for q_hat was one too high
            // u[ix+n .. ix] += v[n .. 0]
            // q_hat -= 1
            if (t >> 127) {
                q_hat -= 1;
                u128 k = 0;
                for (size_t j = 0; j < n; j++) {
                    t = static_cast<u128>(u[ix + j]) + v[j] + k;
                    u[ix + j] = static_cast<uint64_t>(t);
                    k = t >> 64;
                }
                u[ix + n] += static_cast<uint64_t>(k);
            }
            quot[ix] = static_cast<uint64_t>(q_hat);
        }
    }

    template <size_t M, size_t N>
    constexpr div_result<words_t<M>, words_t<N>>
    udivrem(words_t<M> const &u, words_t<N> const &v) noexcept
    {
        auto const m = count_significant_words(u);
        auto const n = count_significant_words(v);

        // Check division by 0
        MONAD_ASSERT(n);
        if (m < n) {
            div_result<words_t<M>, words_t<N>> result;
            result.quot = {0};
            result.rem = {0};
            if consteval {
                for (size_t i = 0; i < std::min(M, N); i++) {
                    result.rem[i] = u[i];
                }
            }
            else {
                if constexpr (M <= N) {
                    std::memcpy(&result.rem, &u, sizeof(u));
                }
                else {
                    std::memcpy(&result.rem, &u, sizeof(result.rem));
                }
            }
            return result;
        }

        if (m == 1) {
            // 1 = m >= n > 0 therefore n = 1
            auto [q0, r0] = div(0, u[0], v[0]);
            return {.quot = {q0}, .rem = {r0}};
        }

        div_result<words_t<M>, words_t<N>> result{.quot = {0}, .rem = {0}};
        if (n == 1) {
            result.rem[0] = long_div(m, &u[0], v[0], &result.quot[0]);
            return result;
        }

        auto const normalize_shift =
            static_cast<uint8_t>(std::countl_zero(v[n - 1]));

        // Extra word so the normalization shift never overflows u
        words_t<M + 1> u_norm;
        u_norm[0] = u[0] << normalize_shift;
#pragma GCC unroll(M)
        for (size_t i = 1; i < M; i++) {
            u_norm[i] = shld(u[i], u[i - 1], normalize_shift);
        }
        u_norm[M] = u[M - 1] >> 1 >> (63 - normalize_shift);

        words_t<N> v_norm;
        v_norm[0] = v[0] << normalize_shift;
#pragma GCC unroll(N)
        for (size_t i = 1; i < N; i++) {
            v_norm[i] = shld(v[i], v[i - 1], normalize_shift);
        }

        knuth_div(m, &u_norm[0], n, &v_norm[0], &result.quot[0]);

#pragma GCC unroll(N)
        for (size_t i = 0; i < n - 1; i++) {
            result.rem[i] = shrd(u_norm[i + 1], u_norm[i], normalize_shift);
        }
        result.rem[n - 1] = u_norm[n - 1] >> normalize_shift;

        return result;
    }
}
