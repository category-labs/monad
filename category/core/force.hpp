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

#include <type_traits>

namespace monad
{
    // Keep a word or pointer in a register across this compiler boundary.
    template <typename T>
        requires(
            (std::is_integral_v<T> || std::is_pointer_v<T>) &&
            sizeof(T) == sizeof(void *))
    [[gnu::always_inline]] constexpr T force(T value) noexcept
    {
        if !consteval {
            asm("" : "+r"(value));
        }
        return value;
    }
}
