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

// Guest shadow of category/vm/runtime/memory/intrinsics.hpp.

#include <category/core/int.hpp>
#include <category/core/runtime/uint256.hpp>

#include <cstdint>

namespace monad::vm::runtime
{
    // Store one byte-swapped word at a time to avoid staging a 32-byte
    // temporary on the stack for a DMA copy. The bytes match store_be.
    [[gnu::always_inline]] inline void store_memory_word(
        uint8_t *const destination, uint256_t const *const value_ptr)
    {
        auto const big_endian_value = bswap(*value_ptr);
        store_le(destination, big_endian_value[0]);
        store_le(destination + 8, big_endian_value[1]);
        store_le(destination + 16, big_endian_value[2]);
        store_le(destination + 24, big_endian_value[3]);
    }
}
