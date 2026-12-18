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

// Inlining policy for runtime functions. The host keeps the compiler's
// choices. The guest's shadow of this header,
// zkvm/category/vm/runtime/inline_policy.hpp, sets its own.

// On execute_call_message's definition.
#define MONAD_EXECUTE_CALL_MESSAGE_INLINE

// On call_impl's definition.
#define MONAD_VM_CALL_IMPL_INLINE

// On the declarations of runtime functions that the guest keeps out of
// line.
#define MONAD_VM_RUNTIME_NOINLINE
