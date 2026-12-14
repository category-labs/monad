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

#include <category/core/runtime/uint256/portable.hpp>
#include <category/core/runtime/uint256/types.hpp>

#include <cstdint>

// ZisK guest replacement for the AVX2/BMI2 x86 intrinsics.
//
// RISC-V has no specialised instructions (mulx, shld, shrd, div, addc/subb)
// corresponding to the x86 backend, so the word-level intrinsics are the
// portable implementations. The guest's own intrinsics are ZisK's precompile
// markers.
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
    using portable::mul_truncating;
    using portable::mulx;
    using portable::shld;
    using portable::shrd;
    using portable::subb;

    // shld and shrd are the portable fallbacks, not instructions.
    inline constexpr bool native_double_shift = false;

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

    // arith256_mod (CSR 0x802): (a * b + c) % mod. The precompile cannot
    // prove a zero modulus; callers handle it first.
    struct Arith256ModParams
    {
        uint64_t const *a;
        uint64_t const *b;
        uint64_t const *c;
        uint64_t const *mod;
        uint64_t *d;
    };

    // Issues the precompile inline and writes the result to d.
    [[gnu::always_inline]] inline void arith256_mod_to(
        uint64_t *const d, uint64_t const *const a, uint64_t const *const b,
        uint64_t const *const c, uint64_t const *const mod) noexcept
    {
        Arith256ModParams const params{a, b, c, mod, d};
        asm volatile("csrs 0x802, %0" : : "r"(&params) : "memory");
    }

    // The result has its own buffer, so the caller may assign it to any of
    // the operands.
    [[gnu::noinline]] inline words_t<4> arith256_mod(
        uint64_t const *const a, uint64_t const *const b,
        uint64_t const *const c, uint64_t const *const mod) noexcept
    {
        words_t<4> d;
        arith256_mod_to(d.data(), a, b, c, mod);
        return d;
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
}
