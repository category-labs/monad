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

// Guest shadow of category/vm/runtime/math.hpp: ADD, SUB, ADDMOD and MULMOD
// call ZisK's precompiles, which write their result straight into the EVM
// stack slot. The other functions match the host header.

#pragma once

#include <category/core/assert.h>
#include <category/core/runtime/uint256.hpp>
#include <category/core/runtime/uint256/intrinsics.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/runtime/math/intrinsics.hpp>
#include <category/vm/runtime/types.hpp>

namespace monad::vm::runtime
{
    // EVM ADD and SUB over two distinct stack slots: the result replaces the
    // second operand, `b`.
    //
    // Each keeps one add256 parameter block with its carry-in fixed, so a call
    // stores three pointers and builds nothing on the stack. The guest is
    // single-threaded and the precompile cannot reenter either function.
    [[gnu::always_inline]]
    constexpr void add(uint256_t const &a, uint256_t &b) noexcept
    {
        if consteval {
            b = a + b;
        }
        else {
            static constinit uint256::intrinsics::Add256Params params{
                nullptr, nullptr, 0, nullptr};
            uint256::intrinsics::add256(
                params,
                a.as_words().data(),
                b.as_words().data(),
                b.as_words().data());
        }
    }

    [[gnu::always_inline]]
    constexpr void sub(uint256_t const &a, uint256_t &b) noexcept
    {
        if consteval {
            b = a - b;
        }
        else {
            // a - b as a + ~b + 1 modulo 2^256, in place.
            static constinit uint256::intrinsics::Add256Params params{
                nullptr, nullptr, 1, nullptr};
            for (size_t i = 0; i < uint256_t::num_words; ++i) {
                b[i] = ~b[i];
            }
            uint256::intrinsics::add256(
                params,
                a.as_words().data(),
                b.as_words().data(),
                b.as_words().data());
        }
    }

    constexpr void udiv(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr) noexcept
    {
        if (*b_ptr == 0) {
            *result_ptr = 0;
            return;
        }

        *result_ptr = *a_ptr / *b_ptr;
    }

    constexpr void sdiv(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr) noexcept
    {
        if (*b_ptr == 0) {
            *result_ptr = 0;
            return;
        }

        *result_ptr = sdivrem(*a_ptr, *b_ptr).quot;
    }

    constexpr void umod(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr) noexcept
    {
        if (*b_ptr == 0) {
            *result_ptr = 0;
            return;
        }

        *result_ptr = *a_ptr % *b_ptr;
    }

    constexpr void smod(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr) noexcept
    {
        if (*b_ptr == 0) {
            *result_ptr = 0;
            return;
        }

        *result_ptr = sdivrem(*a_ptr, *b_ptr).rem;
    }

    constexpr void addmod(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr, uint256_t const *const n_ptr) noexcept
    {
        if (*n_ptr == 0) {
            *result_ptr = 0;
            return;
        }

        if consteval {
            *result_ptr = addmod(*a_ptr, *b_ptr, *n_ptr);
        }
        else {
            // (a * 1 + b) % n, written directly into the result slot.
            uint256::intrinsics::arith256_mod(
                result_ptr->as_words().data(),
                a_ptr->as_words().data(),
                uint256::intrinsics::one_limbs,
                b_ptr->as_words().data(),
                n_ptr->as_words().data());
        }
    }

    constexpr void mulmod(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr, uint256_t const *const n_ptr) noexcept
    {
        if (*n_ptr == 0) {
            *result_ptr = 0;
            return;
        }

        if consteval {
            *result_ptr = mulmod(*a_ptr, *b_ptr, *n_ptr);
        }
        else {
            // (a * b + 0) % n, written directly into the result slot.
            uint256::intrinsics::arith256_mod(
                result_ptr->as_words().data(),
                a_ptr->as_words().data(),
                b_ptr->as_words().data(),
                uint256::intrinsics::zero_limbs,
                n_ptr->as_words().data());
        }
    }

    template <Traits traits>
    [[gnu::always_inline]]
    constexpr uint32_t exp_dynamic_gas_cost_multiplier() noexcept
    {
        static_assert(traits::evm_rev() >= EvmRevision::SpuriousDragon);
        return 50;
    }

    template <Traits traits>
    constexpr void
    exp(Context *ctx, uint256_t *result_ptr, uint256_t const *a_ptr,
        uint256_t const *exponent_ptr) noexcept
    {
        auto const exponent_byte_size = count_significant_bytes(*exponent_ptr);

        auto const exponent_cost = exp_dynamic_gas_cost_multiplier<traits>();

        ctx->deduct_gas(exponent_byte_size * exponent_cost);

        *result_ptr = exp(*a_ptr, *exponent_ptr);
    }
}
