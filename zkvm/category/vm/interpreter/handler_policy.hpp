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

#if !defined(MONAD_ZKVM_ZISK)
    #include_next <category/vm/interpreter/handler_policy.hpp>
#else

namespace monad::vm::interpreter
{
    struct HandlerPolicy
    {
        // Applies F to the argument types handlers thread through the
        // tail-call chain after the common ones. On ZisK, pass the table base
        // in a seventh register argument to avoid reloading it at each
        // dispatch. It is a void const * to avoid a recursive handler type.
        template <template <typename...> typename F>
        using apply = F<void const *>;

        // The table a handler dispatches through, given the instruction table
        // and the threaded arguments: the threaded base, cast back to a
        // pointer to table entries.
        template <typename Table>
        [[gnu::always_inline]] static typename Table::value_type const *
        dispatch_table(Table const &, void const *const base) noexcept
        {
            return static_cast<typename Table::value_type const *>(base);
        }
    };
}

#endif
