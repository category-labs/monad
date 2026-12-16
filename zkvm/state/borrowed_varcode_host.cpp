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

#include <zkvm/state/borrowed_varcode.hpp>

#include <category/core/byte_string.hpp>
#include <category/vm/code.hpp>

#include <cstdint>
#include <memory>
#include <span>

namespace monad::zkvm
{
    vm::SharedVarcode borrowed_varcode(byte_string_view const code)
    {
        auto const bytes = std::span<uint8_t const>{code.data(), code.size()};
        return std::make_shared<vm::Varcode>(vm::make_shared_intercode(bytes));
    }
}
