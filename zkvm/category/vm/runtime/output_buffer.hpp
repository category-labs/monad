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

// zkVM mirror: IDENTITY, RETURN and REVERT reuse one output buffer.

#pragma once

#include <category/core/assert.h>
#include <category/core/likely.h>

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>

namespace monad::vm::runtime
{
    struct CallOutputBuffer
    {
        uint8_t *data;
        std::size_t capacity;
    };

    inline CallOutputBuffer call_output_buffer{};

    // CALL/CREATE clear old return data before running another child. IDENTITY
    // copies from its caller's EVM memory and cannot reenter the VM. When
    // a frame itself returns, it copies from its own EVM memory and will no
    // longer read its child's return data, so it can overwrite that output.
    // A single buffer therefore serves every depth. Top-level consumers must
    // consume/copy their result before the next execution; the guest does so
    // sequentially. Result/Environment destruction must keep free() a no-op.
    // Each growth allocates a larger power of two, starting at 256 bytes.
    // Retained capacities sum to less than twice the largest capacity, plus
    // allocator alignment. Warm requests do not allocate, regardless of caller.
    [[nodiscard]] inline uint8_t *allocate_output_buffer(std::size_t const size)
    {
        auto &buffer = call_output_buffer;
        if (MONAD_UNLIKELY(size > buffer.capacity)) {
            std::size_t capacity = buffer.capacity != 0 ? buffer.capacity : 256;
            while (capacity < size) {
                // Reject an unrepresentable rounded capacity before wrapping.
                MONAD_ASSERT(
                    capacity <= std::numeric_limits<std::size_t>::max() / 2);
                capacity *= 2;
            }
            auto *const data = static_cast<uint8_t *>(std::malloc(capacity));
            MONAD_ASSERT(data != nullptr);
            buffer.data = data;
            buffer.capacity = capacity;
        }
        return buffer.data;
    }

    [[nodiscard]] inline uint8_t *
    allocate_call_output(std::size_t const size, int64_t const depth)
    {
        MONAD_ASSERT(depth >= 0 && depth <= 1024);
        return allocate_output_buffer(size);
    }

}
