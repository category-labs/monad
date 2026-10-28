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

#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/execution/ethereum/db/partial_trie_db.hpp>
#include <category/vm/code.hpp>

namespace monad::vm
{
    class VM;
}

MONAD_NAMESPACE_BEGIN

// Keep one witness bytecode under its verified hash. Each backend directory
// defines it: the ZisK guest moves the code into the VM's code cache, which
// the guest state backend reads first, and leaves code_index empty; the x86
// runner adds it to code_index, which the PartialTrieDb serves.
void add_witness_code(
    vm::VM &, CodeIndex &code_index, bytes32_t const &code_hash,
    vm::SharedIntercode code);

MONAD_NAMESPACE_END
