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

#include <cstdint>
#include <limits>

namespace monad::vm::runtime
{
    // Only eth_call installs a deadline; the guest has no wall clock.
    struct Deadline
    {
        static constexpr int64_t no_deadline =
            std::numeric_limits<int64_t>::max();

        constexpr void set(int64_t) noexcept {}

        [[gnu::always_inline]]
        constexpr bool poll() noexcept
        {
            return false;
        }
    };
}
