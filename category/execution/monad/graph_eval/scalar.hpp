// Copyright (C) 2026 Category Labs, Inc.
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

#include <category/core/result.hpp>
#include <category/execution/monad/graph_eval/constants.hpp>
#include <category/execution/monad/graph_eval/graphcode.hpp>

#include <cstdint>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

struct alignas(TENSOR_DATA_ALIGNMENT) ScalarRegisterFile
{
    uint8_t registers[MAX_SCALAR_REGISTERS][SCALAR_BLOCK_BYTE_SIZE];
};

// Runs Scalar node `out_id`, whose params start at `code`, and moves `code`
// past them. `addresses` has each node's data, the output's included
GraphEvalError eval_scalar(
    Graphcode const &graphcode, uint8_t const *&code, uint8_t *const *addresses,
    ScalarRegisterFile &file, node_id_t out_id);

MONAD_GRAPH_EVAL_NAMESPACE_END
