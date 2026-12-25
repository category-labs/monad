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

#include <category/core/int.hpp>
#include <category/core/runtime/uint256.hpp>

#include <cstdint>

// Word access to EVM memory for MLOAD and MSTORE. The guest's shadow of this
// header, zkvm/category/vm/runtime/memory/intrinsics.hpp, avoids staging the
// word in a 32-byte temporary.

namespace monad::vm::runtime
{
    // Load the 32 big-endian bytes at source into *result_ptr.
    [[gnu::always_inline]] inline void
    load_memory_word(uint256_t *const result_ptr, uint8_t const *const source)
    {
        *result_ptr = load_be_unsafe<uint256_t>(source);
    }

    // Store *value_ptr as 32 big-endian bytes at destination.
    [[gnu::always_inline]] inline void store_memory_word(
        uint8_t *const destination, uint256_t const *const value_ptr)
    {
        store_be(destination, *value_ptr);
    }
}
