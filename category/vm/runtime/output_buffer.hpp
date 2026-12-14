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

#include <cstddef>
#include <cstdint>
#include <cstdlib>

namespace monad::vm::runtime
{
    // The buffer that RETURN or REVERT copies its output into, in a frame at
    // call depth `depth`. The Result that carries the output frees it.
    [[nodiscard]] inline uint8_t *
    allocate_call_output(std::size_t const size, int64_t /* depth */)
    {
        return static_cast<uint8_t *>(std::malloc(size));
    }
}
