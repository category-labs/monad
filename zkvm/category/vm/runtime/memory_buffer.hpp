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

// zkVM mirror: released transaction memory is kept for later growths.

#pragma once

#include <category/core/assert.h>

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>

namespace monad::vm::runtime
{
    struct SpareMemoryBuffer
    {
        uint8_t *data;
        std::size_t capacity;
    };

    // Guest free is a no-op. Reuse only buffers released by Memory; buffers
    // still backing a parent frame or its child's call data remain live.
    // Allocation takes the smallest fit. A full cache keeps the larger buffers;
    // discarded buffers remain allocated. This relies on single-threaded use.
    // The preceding header stores the physical capacity, even when a caller
    // requests less. The caller copies live bytes and zeroes its requested
    // tail.
    inline SpareMemoryBuffer spare_memory_buffers[8]{};

    [[nodiscard]] inline uint8_t *
    allocate_memory_buffer(std::size_t const capacity)
    {
        SpareMemoryBuffer *best_fit = nullptr;
        for (auto &spare : spare_memory_buffers) {
            if (spare.data != nullptr && spare.capacity >= capacity &&
                (best_fit == nullptr || spare.capacity < best_fit->capacity)) {
                best_fit = &spare;
            }
        }
        if (best_fit != nullptr) {
            auto *const data = best_fit->data;
            *best_fit = {};
            return data;
        }
        auto *const base =
            static_cast<uint8_t *>(std::aligned_alloc(32, capacity + 32));
        MONAD_ASSERT(base != nullptr);
        // Reserve 32 bytes for metadata while preserving payload alignment.
        auto *const data = base + 32;
        std::memcpy(data - sizeof(std::size_t), &capacity, sizeof(std::size_t));
        return data;
    }

    inline void release_memory_buffer(uint8_t *const data) noexcept
    {
        std::size_t capacity;
        std::memcpy(&capacity, data - sizeof(std::size_t), sizeof(std::size_t));
        SpareMemoryBuffer *replacement_slot = nullptr;
        for (auto &spare : spare_memory_buffers) {
            if (spare.data == nullptr) {
                replacement_slot = &spare;
                break;
            }
            if (replacement_slot == nullptr ||
                spare.capacity < replacement_slot->capacity) {
                replacement_slot = &spare;
            }
        }
        if (replacement_slot->data == nullptr ||
            replacement_slot->capacity < capacity) {
            *replacement_slot = {data, capacity};
        }
    }
}
