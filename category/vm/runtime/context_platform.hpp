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

// Trailing platform-specific fields of Context. The host has none. The guest's
// shadow of this header, zkvm/category/vm/runtime/context_platform.hpp, adds
// its own; Context holds them [[no_unique_address]], so the host's layout is
// unchanged.

namespace monad::vm::runtime
{
    struct ContextPlatformFields
    {
    };
}
