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

// Guest shadow of category/core/bytes_equal.hpp: one DMA comparison (CSR
// 0x814) in place of a memcmp call.

#include <category/core/config.hpp>

#include <cstddef>
#include <cstdint>

MONAD_NAMESPACE_BEGIN

template <size_t MaxN>
[[gnu::always_inline]] inline bool bytes_equal_prefix(
    unsigned char const *const a, unsigned char const *const b,
    size_t const n) noexcept
{
    if (n == 0) {
        return true;
    }
    uint64_t differ;
    // The transpiler reads the instruction after the marker for the second
    // pointer and the register holding the length; a single asm block stops
    // the compiler from inserting code between them.
    asm("csrrs %0, 0x814, %1\n\t"
        "add x0, %2, %3"
        : "=&r"(differ)
        : "r"(a),
          "r"(b),
          "r"(n),
          // Declare up to MaxN bytes read at each pointer.
          "m"(*reinterpret_cast<unsigned char const(*)[MaxN]>(a)),
          "m"(*reinterpret_cast<unsigned char const(*)[MaxN]>(b)));
    return differ == 0;
}

MONAD_NAMESPACE_END
