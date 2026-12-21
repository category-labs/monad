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

#include <category/core/likely.h>

#include <chrono>
#include <cstdint>
#include <limits>

namespace monad::vm::runtime
{
    struct Deadline
    {
        static constexpr int64_t no_deadline =
            std::numeric_limits<int64_t>::max();

        // Check the clock once per 256 gas checks while a deadline is set.
        static constexpr uint32_t check_interval = 256;

        int64_t deadline_ns = no_deadline;
        uint32_t countdown = check_interval;

        constexpr void set(int64_t const value) noexcept
        {
            deadline_ns = value;
        }

        [[gnu::always_inline]]
        constexpr bool poll() noexcept
        {
            if (MONAD_LIKELY(deadline_ns == no_deadline)) {
                return false;
            }
            if (--countdown != 0) {
                return false;
            }
            countdown = check_interval;
            auto const now_ns =
                std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now().time_since_epoch())
                    .count();
            return now_ns >= deadline_ns;
        }
    };
}
