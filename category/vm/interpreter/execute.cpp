// Copyright (C) 2025 Category Labs, Inc.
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

#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/interpreter/debug.hpp>
#include <category/vm/interpreter/instruction_table.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <category/vm/interpreter/stack_top.hpp>
#include <category/vm/interpreter/trampoline.hpp>
#include <category/vm/runtime/types.hpp>

namespace monad::vm::interpreter
{
    namespace
    {
        // Call the first handler, resolving the table once for the tail-call
        // chain: each argument the handler policy threads through it is
        // initialized with the table's entries.
        template <typename... DispatchArgs>
        [[gnu::always_inline]] inline void enter(
            InstrEvalWith<DispatchArgs...> const handler, runtime::Context &ctx,
            Intercode const &analysis, uint256_t const *const stack_bottom,
            StackTop const stack_top, int64_t const gas_remaining,
            uint8_t const *const instr_ptr,
            [[maybe_unused]] InstrEval const *const entries)
        {
            handler(
                ctx,
                analysis,
                stack_bottom,
                stack_top,
                gas_remaining,
                instr_ptr,
                DispatchArgs{entries}...);
        }

        template <Traits traits>
        void core_loop(
            void *, runtime::Context *ctx, Intercode const *analysis,
            uint256_t *stack_ptr, void *)
        {
            StackTop const stack_top{stack_ptr};
            auto const *const stack_bottom = stack_ptr;
            auto const *const instr_ptr = analysis->code();
            auto const gas_remaining = ctx->gas_remaining;

            if constexpr (debug_enabled) {
                trace(*analysis, gas_remaining, instr_ptr);
            }
            enter(
                instruction_table<traits>[*instr_ptr],
                *ctx,
                *analysis,
                stack_bottom,
                stack_top,
                gas_remaining,
                instr_ptr,
                instruction_table<traits>.data());
        }
    }

    template <Traits traits>
    void execute(
        runtime::Context &ctx, Intercode const &analysis,
        uint256_t *const stack_ptr)
    {
#if defined(MONAD_ZKVM_ZISK)
        // The carry-ins are fixed; zisk_add256 sets the pointers on every call.
        ctx.add256_params.cin = 0;
        ctx.sub256_params.cin = 1;
#endif
        trampoline<core_loop<traits>>(ctx, analysis, stack_ptr);
    }

    EXPLICIT_TRAITS(execute);
}
