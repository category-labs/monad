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

    // One buffer serves every depth: CALL and CREATE clear the previous return
    // data before running a child, IDENTITY cannot reenter the VM, and
    // RETURN, REVERT and IDENTITY copy from EVM memory, so a returning frame
    // may overwrite its child's output. A top-level result must be consumed
    // before the next execution, and free() must stay a no-op for Result and
    // Environment.
    // Doubling keeps the retained capacities below twice the largest.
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
}
