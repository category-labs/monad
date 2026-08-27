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

// Pass the table base in a seventh register argument to avoid reloading it at
// each dispatch. All dispatching handlers must use MONAD_VM_TBL_PARAM and
// MONAD_VM_TBL_ARG.
#define MONAD_VM_TBL_TYPE , void const *
#define MONAD_VM_TBL_PARAM , void const *table_base
#define MONAD_VM_TBL_ARG , table_base
#define MONAD_VM_TABLE_REF (static_cast<InstrEval const *>(table_base))
