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

#include <category/core/config.hpp>

#include <string>

MONAD_NAMESPACE_BEGIN

// Space-separated names of the x86 ISA extensions this build may execute that
// the running CPU (or the OS, for AVX/AVX-512 register state) does not
// support; empty if there are none.
std::string missing_cpu_features();

// Aborts, naming the missing extensions, if missing_cpu_features() is not
// empty. Call at startup: many uses of these extensions sit on paths that only
// some transactions reach (precompiles, natively compiled contracts), so
// without this check an unsupported CPU can run for days before a SIGILL.
void require_cpu_features();

MONAD_NAMESPACE_END
