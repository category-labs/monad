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

#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/vm/code.hpp>
#include <zkvm/guest/witness_codes.hpp>

#include <utility>

MONAD_NAMESPACE_BEGIN

// As on the host, the PartialTrieDb serves the witness codes from code_index.
void add_witness_code(
    vm::VM &, CodeIndex &code_index, bytes32_t const &code_hash,
    vm::SharedIntercode code)
{
    code_index.emplace(code_hash, std::move(code));
}

MONAD_NAMESPACE_END
