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
    // Each node's data, by id, as the run works it out: an input's and most
    // ops' in the arena, a Reshape's its input's, and a Literal's in the code.
    // run() first sets every op's entry to null, which run_ops reads as a node
    // that has no memory yet
    uint8_t **const addresses_;
    ScalarRegisterFile &registers_;
    // The arena memory after the nodes that can still be read: the next
    // node's, as the validator counts it
    uint8_t *top_;
    // The first of the next LOOP's slots in graphcode_.loop_slots(): LOOPs
    // run once each, in the order of the code
    size_t loop_slot_{0};

    Tensor node(node_id_t) const;

    // Arena memory for `bytes` bytes, rounded up to TENSOR_DATA_ALIGNMENT,
    // which the validator checked there's room for
    uint8_t *allocate(uint64_t bytes);

    Result<void> load_inputs();

    // Runs `n_ops` ops, at the top level or in a LOOP's body, the first of
    // which is node `id`
    GraphEvalError run_ops(uint8_t const *&code, size_t id, size_t n_ops);

    // Runs the LOOP whose params start at `code` and whose first node is
    // `id`, and sets `id` to its value's
    GraphEvalError run_loop(uint8_t const *&code, size_t &id);

public:
    // `addresses` has an entry for each of the graph's nodes, and
    // `registers`, for Scalar nodes, is allocated with the arena
    Lite(
        Graphcode const &, State &, std::span<TensorInput const> inputs,
        uint8_t *arena, std::span<uint8_t *> addresses,
        ScalarRegisterFile &registers);

    Result<GraphOutputs> run();
};

MONAD_GRAPH_EVAL_NAMESPACE_END
