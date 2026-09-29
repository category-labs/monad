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

// Guest shadow of category/core/bytes_equal.hpp: DMA comparisons (CSR 0x814)
// in place of byte loops and memcmp calls.

#include <category/core/config.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

MONAD_NAMESPACE_BEGIN

template <size_t N>
[[gnu::always_inline]] constexpr bool
bytes_equal(unsigned char const (&a)[N], unsigned char const (&b)[N]) noexcept
{
    if consteval {
        return std::equal(a, a + N, b);
    }
    if constexpr (N == 32) {
        // Test the last word first, where small big-endian integers differ;
        // if it matches, compare the other 24 bytes by DMA.
        uint64_t a3;
        uint64_t b3;
        std::memcpy(&a3, a + 24, sizeof(a3));
        std::memcpy(&b3, b + 24, sizeof(b3));
        if (a3 != b3) {
            return false;
        }
        uint64_t differ;
        // The transpiler reads the second pointer and the length, 24, from
        // the instruction after the marker; it is not executed as an addition.
        asm("csrrs %0, 0x814, %1\n\t"
            "addi x0, %2, 24"
            : "=&r"(differ)
            : "r"(a),
              "r"(b),
              "m"(*reinterpret_cast<unsigned char const(*)[24]>(a)),
              "m"(*reinterpret_cast<unsigned char const(*)[24]>(b)));
        return differ == 0;
    }
    else if constexpr (N == 20) {
        // Reject addresses on their first eight bytes; if they match, compare
        // the other 12 by DMA.
        uint64_t a0;
        uint64_t b0;
        std::memcpy(&a0, a, sizeof(a0));
        std::memcpy(&b0, b, sizeof(b0));
        if (a0 != b0) {
            return false;
        }
        uint64_t differ;
        // The transpiler reads the second pointer and the length, 12, from
        // the instruction after the marker; it is not executed as an addition.
        asm("csrrs %0, 0x814, %1\n\t"
            "addi x0, %2, 12"
            : "=&r"(differ)
            : "r"(a + 8),
              "r"(b + 8),
              "m"(*reinterpret_cast<unsigned char const(*)[12]>(a + 8)),
              "m"(*reinterpret_cast<unsigned char const(*)[12]>(b + 8)));
        return differ == 0;
    }
    else {
        return std::equal(a, a + N, b);
    }
}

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
