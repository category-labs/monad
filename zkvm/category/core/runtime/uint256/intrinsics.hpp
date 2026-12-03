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
#include <category/core/runtime/uint256/long_division.hpp>
#include <category/core/runtime/uint256/portable.hpp>
#include <category/core/runtime/uint256/types.hpp>

#include <bit>
#include <cstddef>
#include <cstdint>

// ZisK guest replacement for the AVX2/BMI2 x86 intrinsics.
//
// RISC-V has no specialised instructions (mulx, shld, shrd, div, addc/subb)
// corresponding to the x86 backend, so the word-level intrinsics are the
// portable implementations.
//
// On ZisK every executed instruction costs the same and the 256-bit
// precompiles are cheaper than multi-word software arithmetic, so the whole
// 256-bit operations differ from the host's: comparisons that stop at the
// first deciding word, shifts built from plain word shifts, a one-word
// multiply, division through a verified executor hint, and modular
// arithmetic through arith256_mod. Constant evaluation cannot reach a
// precompile and takes a software path.
//
// Precompile operands are four 64-bit limbs, least significant first, at an
// 8-byte aligned address; words_t<4> and uint256_t have that layout. Unless
// stated otherwise an output may alias an input: the emulator (opc_arith256,
// opc_arith256_mod, opc_add256) and the memory trace
// (MemBusHelpers::mem_aligned_op) read every operand before writing a result.

namespace monad::uint256::intrinsics
{
    using portable::addc;
    using portable::div;
    using portable::mulx;
    using portable::shld;
    using portable::shrd;
    using portable::subb;
    using portable::truncating_mul;

    [[gnu::always_inline]] constexpr void keep_live(uint64_t) noexcept {}

    [[gnu::always_inline]] constexpr uint64_t
    force(uint64_t const expr) noexcept
    {
        return expr;
    }

    // ---- ZisK precompile markers ----

    // Aligned 256-bit constants, passed directly to the precompiles.
    alignas(8) inline constexpr uint64_t zero_limbs[4]{0, 0, 0, 0};
    alignas(8) inline constexpr uint64_t one_limbs[4]{1, 0, 0, 0};

    // arith256 (CSR 0x801): high * 2^256 + low = a * b + c.
    struct Arith256Params
    {
        uint64_t const *a;
        uint64_t const *b;
        uint64_t const *c;
        uint64_t *low;
        uint64_t *high;
    };

    [[gnu::always_inline]] inline void
    arith256(Arith256Params const &params) noexcept
    {
        asm volatile("csrs 0x801, %0" : : "r"(&params) : "memory");
    }

    // arith256_mod (CSR 0x802): d = (a * b + c) % mod. The precompile cannot
    // prove a zero modulus; callers handle it first.
    struct Arith256ModParams
    {
        uint64_t const *a;
        uint64_t const *b;
        uint64_t const *c;
        uint64_t const *mod;
        uint64_t *d;
    };

    [[gnu::always_inline]] inline void arith256_mod(
        uint64_t *const d, uint64_t const *const a, uint64_t const *const b,
        uint64_t const *const c, uint64_t const *const mod) noexcept
    {
        Arith256ModParams const params{a, b, c, mod, d};
        asm volatile("csrs 0x802, %0" : : "r"(&params) : "memory");
    }

    // add256 (CSR 0x811): c = a + b + cin, where cin is 0 or 1.
    struct Add256Params
    {
        uint64_t const *a;
        uint64_t const *b;
        uint64_t cin;
        uint64_t *c;
    };

    // The caller owns the parameter block and sets its carry-in, so a block
    // with a fixed carry-in can be reused across calls instead of being
    // rebuilt on the stack each time.
    [[gnu::always_inline]] inline void add256(
        Add256Params &params, uint64_t const *const a, uint64_t const *const b,
        uint64_t *const c) noexcept
    {
        params.a = a;
        params.b = b;
        params.c = c;
        // ZisK requires a nonzero destination register distinct from the
        // input: `=&r` prevents the overlap, and `csrs` (rd = x0) is not a
        // valid add256 marker. The carry-out is discarded.
        uint64_t carry_out;
        asm volatile("csrrs %0, 0x811, %1"
                     : "=&r"(carry_out)
                     : "r"(&params)
                     : "memory");
        (void)carry_out;
    }

    // Compares two 32-byte blocks with the DMA comparison (CSR 0x814). The
    // transpiler reads the instruction after the marker for the second
    // pointer and the length, and emits one comparison for the pair; a single
    // asm block stops the compiler from inserting code between them.
    [[gnu::always_inline]] inline bool
    equal32(uint64_t const *const a, uint64_t const *const b) noexcept
    {
        uint64_t differ;
        asm("csrrs %0, 0x814, %1\n\t"
            // Metadata for ZisK: b and the length; b + 32 is not computed.
            "addi x0, %2, 32"
            : "=&r"(differ)
            : "r"(a),
              "r"(b),
              // Declare both 32-byte reads so the compiler keeps their data.
              "m"(*reinterpret_cast<uint64_t const(*)[4]>(a)),
              "m"(*reinterpret_cast<uint64_t const(*)[4]>(b)));
        return differ == 0;
    }

    // Asks the executor for u / v and u % v: the quotient goes to qr[0..4)
    // and the remainder to qr[4..8). The result is an unverified hint, and
    // the caller must check it. Calls fcall 19 (FCALL_UINT256_DIV_ID)
    // directly, which avoids the copies and the zero-initialisation in
    // ziskos's div_rem256_c.
    [[gnu::always_inline]] inline void division_hint(
        uint64_t (&qr)[8], uint64_t const *const u,
        uint64_t const *const v) noexcept
    {
        asm volatile("csrs 0x8F2, %[u]\n\t" // a parameter: the four words at u
                     "csrs 0x8F2, %[v]\n\t"
                     "csrwi 0x8C0, 19\n\t"
                     "csrs 0x815, %[qr]\n\t" // inputcpy: the eight result words
                     "addi x0, %[qr], 64"
                     :
                     : [u] "r"(u), [v] "r"(v), [qr] "r"(qr)
                     : "memory");
    }

    // ---- Whole 256-bit operations ----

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

    [[gnu::always_inline]] constexpr words_t<4>
    shift_left(words_t<4> const &x, uint8_t const shift) noexcept
    {
        unsigned const bit_shift = shift;
        // Whole-word shifts need a separate path to avoid shifting by 64.
        unsigned const intra_word_shift = bit_shift & 63;
        unsigned const cross_word_shift = 64 - intra_word_shift;
        auto const merge_left_words = [intra_word_shift, cross_word_shift](
                                          uint64_t const upper_word,
                                          uint64_t const lower_word) {
            return (upper_word << intra_word_shift) |
                   (lower_word >> cross_word_shift);
        };
        if (bit_shift < 128) {
            if (bit_shift < 64) {
                if (intra_word_shift == 0) {
                    return x; // bit_shift == 0
                }
                return {
                    x[0] << intra_word_shift,
                    merge_left_words(x[1], x[0]),
                    merge_left_words(x[2], x[1]),
                    merge_left_words(x[3], x[2])};
            }
            if (intra_word_shift == 0) {
                return {0, x[0], x[1], x[2]}; // bit_shift == 64
            }
            return {
                0,
                x[0] << intra_word_shift,
                merge_left_words(x[1], x[0]),
                merge_left_words(x[2], x[1])};
        }
        if (bit_shift < 192) {
            if (intra_word_shift == 0) {
                return {0, 0, x[0], x[1]}; // bit_shift == 128
            }
            return {
                0, 0, x[0] << intra_word_shift, merge_left_words(x[1], x[0])};
        }
        return {0, 0, 0, x[0] << intra_word_shift};
    }

    // `fill` is the word shifted in from the top: all ones for an arithmetic
    // shift of a negative value, zero otherwise.
    template <bool arithmetic>
    [[gnu::always_inline]] constexpr words_t<4> shift_right(
        words_t<4> const &x, uint8_t const shift, uint64_t const fill) noexcept
    {
        unsigned const bit_shift = shift;
        // Keep whole-word shifts separate; top_word and fill preserve the
        // sign.
        unsigned const intra_word_shift = bit_shift & 63;
        unsigned const cross_word_shift = 64 - intra_word_shift;
        auto const merge_right_words = [intra_word_shift, cross_word_shift](
                                           uint64_t const upper_word,
                                           uint64_t const lower_word) {
            return (lower_word >> intra_word_shift) |
                   (upper_word << cross_word_shift);
        };
        uint64_t top_word;
        if constexpr (arithmetic) {
            top_word = static_cast<uint64_t>(
                static_cast<int64_t>(x[3]) >> intra_word_shift);
        }
        else {
            top_word = x[3] >> intra_word_shift;
        }
        if (bit_shift < 128) {
            if (bit_shift < 64) {
                if (intra_word_shift == 0) {
                    return x; // bit_shift == 0
                }
                return {
                    merge_right_words(x[1], x[0]),
                    merge_right_words(x[2], x[1]),
                    merge_right_words(x[3], x[2]),
                    top_word};
            }
            if (intra_word_shift == 0) {
                return {x[1], x[2], x[3], fill}; // bit_shift == 64
            }
            return {
                merge_right_words(x[2], x[1]),
                merge_right_words(x[3], x[2]),
                top_word,
                fill};
        }
        if (bit_shift < 192) {
            if (intra_word_shift == 0) {
                return {x[2], x[3], fill, fill}; // bit_shift == 128
            }
            return {merge_right_words(x[3], x[2]), top_word, fill, fill};
        }
        return {top_word, fill, fill, fill};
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
                mulx(lhs[0], rhs[0], hi, lo);
                return {lo, hi, 0, 0};
            }
        }
        return truncating_mul<4, 4, 4>(lhs, rhs);
    }

    // Checks an executor division hint: q * v + r == u over the full 512
    // bits, and r < v. For v != 0 the two conditions determine q and r, so a
    // hint that passes is the quotient and remainder. Halts otherwise.
    [[gnu::always_inline]] inline div_result<words_t<4>> verify_division_hint(
        words_t<4> const &u, words_t<4> const &v,
        uint64_t const (&qr)[8]) noexcept
    {
        alignas(8) uint64_t d[8]; // q * v + r, low half then high half
        arith256({qr, v.data(), qr + 4, d, d + 4});
        words_t<4> const q{qr[0], qr[1], qr[2], qr[3]};
        words_t<4> const r{qr[4], qr[5], qr[6], qr[7]};
        MONAD_ASSERT(equal32(d, u.data()) && equal32(d + 4, zero_limbs));
        MONAD_ASSERT(less(r, v));
        return {.quot = q, .rem = r};
    }

    // The primitives long_division.hpp is instantiated with.
    struct word_ops
    {
        [[gnu::always_inline]] static constexpr div_result<uint64_t>
        div(uint64_t const u_hi, uint64_t const u_lo, uint64_t const v) noexcept
        {
            return portable::div(u_hi, u_lo, v);
        }

        [[gnu::always_inline]] static constexpr uint64_t shld(
            uint64_t const high, uint64_t const low,
            uint8_t const shift) noexcept
        {
            return portable::shld(high, low, shift);
        }

        [[gnu::always_inline]] static constexpr uint64_t shrd(
            uint64_t const high, uint64_t const low,
            uint8_t const shift) noexcept
        {
            return portable::shrd(high, low, shift);
        }
    };

    // Multi-word division in software. Asserts that v is nonzero.
    template <size_t M, size_t N>
    [[gnu::always_inline]] constexpr div_result<words_t<M>, words_t<N>>
    udivrem(words_t<M> const &u, words_t<N> const &v) noexcept
    {
        return long_division::udivrem<word_ops>(u, v);
    }

    // 256-bit division, preferred over the template above for four-word
    // operands. Asserts that v is nonzero.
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
        // For v = 2^k, a shift and mask replace the division hint and its
        // verification. Check the low word first to quickly reject common
        // divisors with multiple set bits (e.g. decimal scales).
        if ((v[0] & (v[0] - 1)) == 0) {
            // The index of v's only nonzero word, if that word is a single
            // bit.
            size_t word = 4;
            if (v[0] != 0) {
                if ((v[1] | v[2] | v[3]) == 0) {
                    word = 0;
                }
            }
            else if (v[1] != 0) {
                if ((v[1] & (v[1] - 1)) == 0 && (v[2] | v[3]) == 0) {
                    word = 1;
                }
            }
            else if (v[2] != 0) {
                if ((v[2] & (v[2] - 1)) == 0 && v[3] == 0) {
                    word = 2;
                }
            }
            else if ((v[3] & (v[3] - 1)) == 0) {
                word = 3;
            }
            if (word < 4) {
                unsigned const k =
                    64 * static_cast<unsigned>(word) +
                    static_cast<unsigned>(std::countr_zero(v[word]));
                // v - 1: ones below bit k.
                words_t<4> rem{};
                for (size_t i = 0; i < word; ++i) {
                    rem[i] = u[i];
                }
                rem[word] = u[word] & (v[word] - 1);
                return {
                    .quot = shift_right<false>(u, static_cast<uint8_t>(k), 0),
                    .rem = rem};
            }
        }
        // For 64-bit operands, use native division instead of the hint.
        if ((u[1] | u[2] | u[3] | v[1] | v[2] | v[3]) == 0) {
            return {
                .quot = {u[0] / v[0], 0, 0, 0}, .rem = {u[0] % v[0], 0, 0, 0}};
        }
        // The hint reads the operands in place and lands in its own buffer,
        // which keeps x /= x correct.
        static_assert(alignof(words_t<4>) >= 8);
        alignas(8) uint64_t qr[8];
        division_hint(qr, u.data(), v.data());
        return verify_division_hint(u, v, qr);
    }

    // (a * b + c) % mod for mod != 0. The result has its own buffer, so the
    // caller may assign it to any of the operands.
    [[gnu::noinline]] inline words_t<4> mul_add_mod(
        uint64_t const *const a, uint64_t const *const b,
        uint64_t const *const c, uint64_t const *const mod) noexcept
    {
        words_t<4> d;
        arith256_mod(d.data(), a, b, c, mod);
        return d;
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
        return mul_add_mod(x.data(), one_limbs, y.data(), mod.data());
    }

    [[gnu::always_inline]] constexpr words_t<4> mulmod(
        words_t<4> const &u, words_t<4> const &v,
        words_t<4> const &mod) noexcept
    {
        if consteval {
            return udivrem(portable::truncating_mul<8, 4, 4>(u, v), mod).rem;
        }
        if (!is_nonzero(mod)) {
            return {0, 0, 0, 0};
        }
        return mul_add_mod(u.data(), v.data(), zero_limbs, mod.data());
    }
}
