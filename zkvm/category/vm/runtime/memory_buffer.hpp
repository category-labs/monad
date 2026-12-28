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
#include <category/core/likely.h>
#include <category/core/runtime/non_temporal_memory.hpp>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>

namespace monad::vm::runtime
{
    struct SpareMemoryBuffer
    {
        uint8_t *data;
        std::size_t capacity;
    };

    // Guest free is a no-op, so a discarded buffer remains allocated. Memory
    // releases a buffer once no frame or call data refers to it. The header
    // before a buffer keeps its physical capacity across smaller requests; the
    // caller initializes the capacity it requested. Single-threaded use only.
    //
    // New buffers are rounded up to a power of two, so a released buffer
    // serves every later request of its class: transactions whose memory
    // rises by a word each would otherwise allocate a new buffer apiece.
    // Within a transaction, a growth asks for twice a total that already
    // exceeds the previous request, so it lands in a larger class; every
    // buffer returns to the cache when its transaction ends. While at most
    // eight classes are in use, each is allocated once and the retained
    // buffers sum to less than twice the largest.
    //
    // A growth that still fits its buffer's class extends it in place
    // instead: only the new part is zeroed, and the frame's capacity stays the
    // zeroed part. A transaction then allocates again only when its total
    // exceeds the class.
    inline SpareMemoryBuffer spare_memory_buffers[8]{};

    // Buffers made here, so that a growth can tell them from the pool's
    // message buffer, which has no header. The 8 MiB message buffer must be
    // exceeded before a growth allocates here. Its request is twice the new
    // total, so rounding makes every new buffer at least 32 MiB. Sixteen
    // such buffers exceed the guest's 512 MiB RAM; a full table can only be
    // reached by tests with a smaller initial buffer. If it fills, a buffer
    // without an entry simply cannot be extended in place.
    inline uint8_t *allocated_memory_buffers[16]{};

    [[nodiscard]] inline uint8_t *
    allocate_memory_buffer(std::size_t const requested)
    {
        // bit_ceil is defined only when the class is representable.
        MONAD_ASSERT(
            requested <= (std::numeric_limits<std::size_t>::max() >> 1) + 1);
        std::size_t const capacity = std::bit_ceil(requested);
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
        for (auto *&allocated : allocated_memory_buffers) {
            if (allocated == nullptr) {
                allocated = data;
                break;
            }
        }
        return data;
    }

    // The physical capacity of a buffer in allocated_memory_buffers, or zero.
    [[nodiscard]] inline std::size_t
    memory_buffer_capacity(uint8_t const *const data) noexcept
    {
        for (auto const *const allocated : allocated_memory_buffers) {
            if (allocated != nullptr && allocated == data) {
                std::size_t capacity;
                std::memcpy(
                    &capacity, data - sizeof(std::size_t), sizeof(std::size_t));
                return capacity;
            }
        }
        return 0;
    }

    [[nodiscard]] inline bool try_grow_memory_buffer_in_place(
        uint8_t *const data, std::size_t const parent_total_size,
        uint32_t &frame_capacity, std::size_t const new_total_size,
        std::size_t const new_total_capacity)
    {
        std::size_t const physical = memory_buffer_capacity(data);
        if (MONAD_LIKELY(physical < new_total_size)) {
            return false;
        }

        // Only the current frame's capacity is known to be zeroed. A reused
        // buffer may contain stale bytes beyond it.
        std::size_t const zeroed_end = parent_total_size + frame_capacity;
        std::size_t const new_end =
            std::min<std::size_t>(physical, new_total_capacity);
        MONAD_DEBUG_ASSERT(zeroed_end < new_total_size);
        non_temporal_bzero(data + zeroed_end, new_end - zeroed_end);
        frame_capacity = static_cast<uint32_t>(new_end - parent_total_size);
        return true;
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
