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

#include <category/core/assert.h>
#include <category/core/config.hpp>

#include <cstddef>
#include <cstdlib>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

// Zero-filled blocks that live as long as the arena. The zkVM guest's shadow
// of this header takes them from fresh memory, which already reads as zero,
// and never frees them.
class ZeroedArena
{
    std::vector<void *> blocks_;

public:
    ZeroedArena() = default;
    ZeroedArena(ZeroedArena const &) = delete;
    ZeroedArena &operator=(ZeroedArena const &) = delete;

    ZeroedArena(ZeroedArena &&) noexcept = default;

    ZeroedArena &operator=(ZeroedArena &&other) noexcept
    {
        // other frees this arena's previous blocks when it is destroyed.
        std::swap(blocks_, other.blocks_);
        return *this;
    }

    ~ZeroedArena()
    {
        for (void *const block : blocks_) {
            std::free(block);
        }
    }

    // A zero-filled block of `bytes` bytes, aligned for any fundamental type.
    [[nodiscard]] void *allocate(size_t const bytes)
    {
        blocks_.reserve(blocks_.size() + 1);
        void *const block = std::calloc(bytes == 0 ? 1 : bytes, 1);
        MONAD_ASSERT(block != nullptr);
        blocks_.push_back(block);
        return block;
    }
};

MONAD_NAMESPACE_END
