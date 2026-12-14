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

// Guest shadow of category/vm/runtime/inline_policy.hpp.

// Inline execute_call_message into its callers, the runtime's call
// functions among them: out of line, every CALL pays a call to its body.
#define MONAD_EXECUTE_CALL_MESSAGE_INLINE [[gnu::always_inline]] inline

// Inline call_impl into each call opcode: no argument or result copies, and
// each caller's constant call kind and flags remove unused branches.
#define MONAD_VM_CALL_IMPL_INLINE [[gnu::always_inline]] inline

// Keep SHA3, account and code queries, transient storage, logs,
// BLOCKHASH, CALL, CALLCODE and CREATE out of the interpreter's
// fixed-size opcode slots (execute.cpp): inlined there, their bodies
// overflow a slot.
#define MONAD_VM_RUNTIME_NOINLINE [[gnu::noinline]]
