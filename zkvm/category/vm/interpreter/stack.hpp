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

#include <category/core/assert.h>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/interpreter/stack_top.hpp>
#include <category/vm/interpreter/types.hpp>

#include <cstddef>
#include <cstdint>

namespace monad::vm::interpreter
{
    using enum runtime::StatusCode;

    // stack_top + (-delta), for the fused handlers.
    constexpr StackTop
    operator-(StackTop const stack_top, std::ptrdiff_t const delta)
    {
        return stack_top + (-delta);
    }

    // Checkpoints of targets that defer gas checks (MONAD_VM_SHOULD_CHECK_GAS).
    // Keep gas checks before observable effects and jumps. Other opcodes
    // still charge gas, but may defer exhaustion to the next checkpoint.
    // Host reads also need a checkpoint: even a discarded read may require
    // a witness entry. STOP, RETURN and REVERT check before ending the frame.
    // SDIV must not run unpaid: it is the dearest opcode to prove for its gas.
    consteval bool
    should_check_gas(uint8_t const op, bool const dynamic_gas) noexcept
    {
        using enum compiler::EvmOpCode;
        // Existing memory is frame-local; growth checks gas before resizing.
        if (op == MLOAD || op == MSTORE || op == MSTORE8) {
            return false;
        }
        return dynamic_gas || op == JUMP || op == JUMPI || op == GAS ||
               op == TSTORE || op == SELFDESTRUCT || op == BLOCKHASH ||
               op == SELFBALANCE || op == TLOAD || op == SDIV;
    }

    // Once its gas runs out, a frame that defers its checks only moves forward
    // in its code. With this much gas per byte when it starts, and again after
    // each call, what it does not pay stays small beside what it pays.
#if defined(MONAD_ZKVM_GAS_SELFTEST)
    inline int64_t deferred_gas_per_byte = 0; // The self-test runs both ways.
#else
    inline constexpr int64_t deferred_gas_per_byte = 2;
#endif

    [[gnu::always_inline]] inline bool is_short_of_gas(
        runtime::Context const &ctx, int64_t const gas_remaining) noexcept
    {
        return gas_remaining < static_cast<int64_t>(ctx.platform.code_bound) *
                                   deferred_gas_per_byte;
    }

    // Separate entry points for the same errors; keep them out of line.
    [[noreturn, gnu::noinline, gnu::cold]] inline void
    exit_out_of_gas(runtime::Context &ctx) noexcept
    {
        ctx.exit(OutOfGas);
    }

    [[noreturn, gnu::noinline, gnu::cold]] inline void
    exit_stack_overflow(runtime::Context &ctx) noexcept
    {
        ctx.exit(Error);
    }

    // Shared operand-count check for individual opcodes and fused sequences.
    template <int32_t Required>
    [[gnu::always_inline]] inline bool
    stack_holds(StackTop const top, uint256_t const *const stack_lower_bound)
    {
        auto const *const stack_top = top.next_slot();
        if constexpr (Required == 0) {
            return true;
        }
        else if constexpr (Required == MONAD_VM_STACK_LOWER_BOUND_BIAS) {
            return stack_top >= stack_lower_bound;
        }
        else if constexpr (Required == MONAD_VM_STACK_LOWER_BOUND_BIAS + 1) {
            return stack_top > stack_lower_bound;
        }
        else {
            return stack_top >=
                   stack_lower_bound +
                       (Required - MONAD_VM_STACK_LOWER_BOUND_BIAS);
        }
    }

    // Charges Instr's static gas; false if there is not enough. A deferred
    // check (MONAD_VM_SHOULD_CHECK_GAS) returns true.
    template <uint8_t Instr, Traits traits>
    [[gnu::always_inline]] inline bool charge_gas(int64_t &gas_remaining)
    {
        static constexpr auto info = compiler::opcode_table<traits>[Instr];

        if constexpr (info.min_gas > 0) {
            gas_remaining -= info.min_gas;
            if constexpr (MONAD_VM_SHOULD_CHECK_GAS(Instr, info.dynamic_gas)) {
                return gas_remaining >= 0;
            }
        }
        return true;
    }

    // False if Instr would underflow the stack. Shift is the net stack change
    // from earlier fused opcodes.
    template <uint8_t Instr, Traits traits, ptrdiff_t Shift>
    [[gnu::always_inline]] inline bool has_operands(
        uint256_t const *const stack_lower_bound, StackTop const stack_top)
    {
        static_assert(!compiler::has_operand_dependent_stack_effect(Instr));
        static constexpr auto info = compiler::opcode_table<traits>[Instr];

        MONAD_DEBUG_ASSERT(
            stack_top.next_slot() + Shift -
                (stack_lower_bound - MONAD_VM_STACK_LOWER_BOUND_BIAS) <=
            1024);
        return stack_holds<info.min_stack>(
            stack_top + Shift, stack_lower_bound);
    }

    // False if Instr would overflow the stack.
    template <uint8_t Instr, Traits traits, ptrdiff_t Shift>
    [[gnu::always_inline]] inline bool
    has_room(uint256_t const *const stack_limit, StackTop const stack_top)
    {
        static_assert(!compiler::has_operand_dependent_stack_effect(Instr));
        static constexpr auto info = compiler::opcode_table<traits>[Instr];
        static constexpr auto delta = info.stack_increase - info.min_stack;

        // Assuming a valid input stack, only instructions that grow it can
        // overflow. For them delta == 1, so the adjustment is zero.
        if constexpr (delta > 0) {
            return stack_top.next_slot() + Shift < stack_limit + (1 - delta);
        }
        return true;
    }

    struct Eip8024Operands
    {
        ptrdiff_t n;
        ptrdiff_t m; // meaningful only for EXCHANGE
    };

    template <uint8_t Instr, Traits traits>
    [[gnu::always_inline]] inline Eip8024Operands check_requirements_eip8024(
        runtime::Context &ctx, uint256_t const *const stack_lower_bound,
        StackTop const stack_top, int64_t &gas_remaining, uint8_t const imm)
    {
        static constexpr auto info = compiler::opcode_table<traits>[Instr];

        // Checked before gas, so it fails as INVALID (matches compiler).
        if (MONAD_UNLIKELY(!compiler::eip8024_immediate_valid(Instr, imm))) {
            ctx.exit(Error);
        }

        gas_remaining -= info.min_gas;
        if (MONAD_UNLIKELY(gas_remaining < 0)) {
            ctx.exit(OutOfGas);
        }

        auto const operands = compiler::eip8024_operands(Instr, imm);
        ptrdiff_t const min_stack =
            compiler::eip8024_stack_effect(Instr, operands).min_stack;

        auto const stack_size =
            stack_top.next_slot() -
            (stack_lower_bound - MONAD_VM_STACK_LOWER_BOUND_BIAS);
        MONAD_DEBUG_ASSERT(stack_size <= 1024);
        if (MONAD_UNLIKELY(stack_size < min_stack)) {
            ctx.exit(Error);
        }

        static constexpr auto delta = info.stack_increase - info.min_stack;
        if constexpr (delta > 0) {
            static constexpr auto max_safe_size = 1024 - delta;
            if (MONAD_UNLIKELY(stack_size > max_safe_size)) {
                ctx.exit(Error);
            }
        }

        return {operands.first, operands.second};
    }

    [[gnu::always_inline]] inline void
    push(StackTop const stack_top, uint256_t const &x)
    {
        *stack_top.next_slot() = x;
    }

    [[gnu::always_inline]] inline uint256_t &pop(StackTop &stack_top)
    {
        return *stack_top--;
    }

    [[gnu::always_inline]] inline auto pop_for_overwrite(StackTop &stack_top)
    {
        auto const &a = pop(stack_top);
        return std::tie(a, *stack_top);
    }

    [[gnu::always_inline]] inline auto top_two(StackTop const stack_top)
    {
        auto const &a = *stack_top;
        return std::tie(a, stack_top[-1]);
    }
}
