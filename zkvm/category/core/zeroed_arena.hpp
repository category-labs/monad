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

// Guest shadow of category/core/zeroed_arena.hpp. The guest's allocators
// never reuse memory: operator delete (zkvm/core/libstdcxx.cpp) and free
// (zkvm/core/libc.cpp) do nothing, and ZisK memory reads as zero before its
// first write. A fresh block is therefore zero without clearing, and it is
// never freed.

#include <category/core/config.hpp>

#include <cstddef>
#include <new>

MONAD_NAMESPACE_BEGIN

class ZeroedArena
{
public:
    [[nodiscard, gnu::always_inline]] void *allocate(size_t const bytes)
    {
        return ::operator new(bytes);
    }
};

MONAD_NAMESPACE_END
