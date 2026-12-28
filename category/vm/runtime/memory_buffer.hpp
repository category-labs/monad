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

#include <cstddef>
#include <cstdint>
#include <cstdlib>

namespace monad::vm::runtime
{
    // Overflow memory beyond the pool buffer. capacity must be a multiple of
    // 32; the caller initializes all requested bytes before reading them.
    [[nodiscard]] inline uint8_t *
    allocate_memory_buffer(std::size_t const capacity)
    {
        return static_cast<uint8_t *>(std::aligned_alloc(32, capacity));
    }

    // Release a buffer from allocate_memory_buffer once no frame reads it.
    inline void release_memory_buffer(uint8_t *const data) noexcept
    {
        std::free(data);
    }

    // Host buffers have exactly their requested capacity; growth allocates.
    // A version that returns true leaves the parents' bytes and the frame's
    // capacity covering the new total, with the bytes it added zeroed.
    [[nodiscard]] inline bool try_grow_memory_buffer_in_place(
        uint8_t *, std::size_t, uint32_t &, std::size_t, std::size_t) noexcept
    {
        return false;
    }
}
