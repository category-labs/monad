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

// Platform-specific kernels for the runtime math interface. The host build
// links the hand-rolled x86 assembly for `mul` via the extern declarations
// below and uses the uint256 operators for the rest.

#pragma once

#include <category/core/runtime/uint256.hpp>

// It is assumed that if the `result` pointer overlaps with `left` and/or
// `right`, then `result` pointer is equal to `left` and/or `right`.
extern "C" void monad_vm_runtime_mul(
    monad::uint256_t *result, monad::uint256_t const *left,
    monad::uint256_t const *right) noexcept;

// It is assumed that if the `result` pointer overlaps with `left` and/or
// `right`, then `result` pointer is equal to `left` and/or `right`.
extern "C" void monad_vm_runtime_mul_192(
    monad::uint256_t *result, monad::uint256_t const *left,
    monad::uint256_t const *right) noexcept;

namespace monad::vm::runtime
{
    constexpr void (*mul)(
        uint256_t *, uint256_t const *,
        uint256_t const *) noexcept = monad_vm_runtime_mul;

    // EVM ADD and SUB over two distinct stack slots: the result replaces the
    // second operand, `b`.
    [[gnu::always_inline]]
    constexpr void add(uint256_t const &a, uint256_t &b) noexcept
    {
        b = a + b;
    }

    [[gnu::always_inline]]
    constexpr void sub(uint256_t const &a, uint256_t &b) noexcept
    {
        b = a - b;
    }

    // EVM ADDMOD and MULMOD for n != 0. The result may alias an operand.
    [[gnu::always_inline]]
    constexpr void addmod_nonzero(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr, uint256_t const *const n_ptr) noexcept
    {
        *result_ptr = addmod(*a_ptr, *b_ptr, *n_ptr);
    }

    [[gnu::always_inline]]
    constexpr void mulmod_nonzero(
        uint256_t *const result_ptr, uint256_t const *const a_ptr,
        uint256_t const *const b_ptr, uint256_t const *const n_ptr) noexcept
    {
        *result_ptr = mulmod(*a_ptr, *b_ptr, *n_ptr);
    }
}
