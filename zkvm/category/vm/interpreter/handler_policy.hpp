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

// Settings of the guest's interpreter handlers. The host interpreter has no
// such header: its handlers read the dispatch table directly.

// Inline handlers into their opcode slots in execute.cpp. Slots contain copies
// specialized by instruction-pointer lag, or relays to oversized bodies.
// Tail-called helpers remain separate functions (MONAD_VM_TWIN_CALL); handler
// pointers carry no calling-convention attribute (MONAD_VM_POINTER_CALL).
#define MONAD_VM_INSTRUCTION_CALL __attribute__((always_inline)) inline
#define MONAD_VM_INLINE_INSTRUCTION_CALL MONAD_VM_INSTRUCTION_CALL
#define MONAD_VM_TWIN_CALL
#define MONAD_VM_POINTER_CALL

// Bias stack_lower_bound from the array's beginning. With StackTop's one-past
// pointer, a bias of one makes both one- and two-operand checks compare
// directly against stack_lower_bound (>= and > respectively).
#define MONAD_VM_STACK_LOWER_BOUND_BIAS 1

// Pass the stack limit instead of the code analysis as the handlers' second
// argument, to avoid loading it from ctx on each overflow check. Handlers read
// the code metadata through FrameCode (instruction_table.hpp).
#define MONAD_VM_DISPATCH_STATE_TYPE uint256_t const *
#define MONAD_VM_DISPATCH_STATE_PARAM uint256_t const *stack_limit
#define MONAD_VM_DISPATCH_STATE_ARG stack_limit
#define MONAD_VM_CODE_VIEW (::monad::vm::interpreter::FrameCode{ctx})
#define MONAD_VM_STACK_LIMIT stack_limit

// Pass the table base in a seventh register argument to avoid reloading it at
// each dispatch: the slots' base where the revision has them
// (dispatch_table, instruction_table.hpp), the table's otherwise. All
// dispatching handlers must use MONAD_VM_TBL_PARAM and MONAD_VM_TBL_ARG.
#define MONAD_VM_TBL_TYPE , void const *
#define MONAD_VM_TBL_PARAM , void const *table_base
#define MONAD_VM_TBL_ARG , table_base
#define MONAD_VM_TABLE_REF (dispatch_table<traits>(table_base))

// Gas checks wait for checkpoints (should_check_gas) unless the gas self-tests
// ask for eager checks.
#if !defined(MONAD_ZKVM_GAS_CHECK_EVERY_OPCODE)
    #define MONAD_VM_SHOULD_CHECK_GAS(Instr, DYNAMIC)                          \
        ::monad::vm::interpreter::should_check_gas((Instr), (DYNAMIC))
#else
    #define MONAD_VM_SHOULD_CHECK_GAS(Instr, DYNAMIC) true
#endif
