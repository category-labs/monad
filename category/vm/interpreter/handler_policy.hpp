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

// Host settings of the interpreter handlers. Guest builds override them through
// their shadow header.

namespace monad::vm::interpreter
{
    struct HandlerPolicy
    {
        // Applies F to the argument types handlers thread through the
        // tail-call chain after the common ones. None here, so handlers take
        // only the common arguments.
        template <template <typename...> typename F>
        using apply = F<>;

        // The table a handler dispatches through, given the instruction table
        // and the threaded arguments: the instruction table itself.
        template <typename Table>
        [[gnu::always_inline]] static constexpr Table const &
        dispatch_table(Table const &instruction_table) noexcept
        {
            return instruction_table;
        }
    };
}
