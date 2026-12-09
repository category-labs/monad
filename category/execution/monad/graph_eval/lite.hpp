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
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/graphcode.hpp>
#include <category/execution/monad/graph_eval/references.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>

#include <cstdint>
#include <span>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

struct ScalarRegisterFile;

class Lite
{
    Graphcode const &graphcode_;
    State &state_;
    std::span<TensorInput const> const inputs_;
    uint8_t *const arena_;
    ScalarRegisterFile &registers_;

    Tensor node(node_id_t) const;

    Result<void> load_inputs();

public:
    // `registers`, for Scalar nodes, is allocated with the arena
    Lite(
        Graphcode const &, State &, std::span<TensorInput const> inputs,
        uint8_t *arena, ScalarRegisterFile &registers);

    Result<GraphOutputs> run();
};

MONAD_GRAPH_EVAL_NAMESPACE_END
