// Copyright (C) 2025 Category Labs, Inc.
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

// Guest kernels for the runtime math interface: MUL, ADD, SUB, ADDMOD and
// MULMOD call ZisK's precompiles, which write their result straight into the
// EVM stack slot.

#pragma once

#include <category/core/runtime/uint256.hpp>
#include <category/core/runtime/uint256/intrinsics.hpp>

#include <cstddef>

namespace monad::vm::runtime
{
    inline void
    mul(uint256_t *result_ptr, uint256_t const *a_ptr,
        uint256_t const *b_ptr) noexcept
    {
        // a * b + 0 = high * 2^256 + low; MUL keeps the low half. Only EVM MUL
        // takes this path: operator* stays in software, which is cheaper for
        // the small operands of general-purpose multiplication.
        //
        // One parameter block is reused, with only a, b and low changing per
        // call: the guest is single-threaded and the precompile cannot
        // reenter mul. Constant initialization avoids a guard on each call.
        alignas(8) static uint64_t high[4];
        static constinit uint256::intrinsics::Arith256Params params{
            nullptr, nullptr, uint256::intrinsics::zero_limbs, nullptr, high};
        params.a = a_ptr->as_words().data();
        params.b = b_ptr->as_words().data();
        // The result may alias a or b.
        params.low = result_ptr->as_words().data();
        uint256::intrinsics::arith256(params);
    }

    // EVM ADD and SUB over two distinct stack slots: the result replaces the
    // second operand, `b`.
    //
    // Each keeps one add256 parameter block with its carry-in fixed, so a call
    // stores three pointers and builds nothing on the stack. The guest is
    // single-threaded and the precompile cannot reenter either function.
    [[gnu::always_inline]]
    inline void add(uint256_t const &a, uint256_t &b) noexcept
    {
        static constinit uint256::intrinsics::Add256Params params{
            nullptr, nullptr, 0, nullptr};
        uint256::intrinsics::add256(
            params,
            a.as_words().data(),
            b.as_words().data(),
            b.as_words().data());
    }

    [[gnu::always_inline]]
    inline void sub(uint256_t const &a, uint256_t &b) noexcept
    {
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

    // EVM ADDMOD and MULMOD for n != 0: arith256_mod writes the result
    // straight into its stack slot, which may be one of the operands.
    [[gnu::always_inline]]
    inline void addmod_nonzero(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr, uint256_t const *const n_ptr) noexcept
    {
        // (a * 1 + b) % n
        uint256::intrinsics::arith256_mod_to(
            result_ptr->as_words().data(),
            a_ptr->as_words().data(),
            uint256::intrinsics::one_limbs,
            b_ptr->as_words().data(),
            n_ptr->as_words().data());
    }

    [[gnu::always_inline]]
    inline void mulmod_nonzero(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr, uint256_t const *const n_ptr) noexcept
    {
        // (a * b + 0) % n
        uint256::intrinsics::arith256_mod_to(
            result_ptr->as_words().data(),
            a_ptr->as_words().data(),
            b_ptr->as_words().data(),
            uint256::intrinsics::zero_limbs,
            n_ptr->as_words().data());
    }
}
