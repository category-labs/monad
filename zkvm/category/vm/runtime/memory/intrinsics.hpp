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
    // Load four words directly to avoid a 32-byte DMA copy to the stack.
    // Big-endian order puts the first word in the highest result limb. Read
    // all words before writing, in case source and result overlap.
    [[gnu::always_inline]] inline void
    load_memory_word(uint256_t *const result_ptr, uint8_t const *const source)
    {
        auto const word3 = load_be_unsafe<uint64_t>(source);
        auto const word2 = load_be_unsafe<uint64_t>(source + 8);
        auto const word1 = load_be_unsafe<uint64_t>(source + 16);
        auto const word0 = load_be_unsafe<uint64_t>(source + 24);
        (*result_ptr)[0] = word0;
        (*result_ptr)[1] = word1;
        (*result_ptr)[2] = word2;
        (*result_ptr)[3] = word3;
    }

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
