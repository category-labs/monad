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

#include <category/core/config.hpp>

#include <algorithm>
#include <cstddef>

MONAD_NAMESPACE_BEGIN

// Whether the N bytes at a and b are equal. The size is a template parameter
// so that the zkVM guest's shadow of this header can pick a comparison per
// size.
template <size_t N>
[[gnu::always_inline]] constexpr bool
bytes_equal(unsigned char const (&a)[N], unsigned char const (&b)[N]) noexcept
{
    return std::equal(a, a + N, b);
}

MONAD_NAMESPACE_END
