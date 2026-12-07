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
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/constants.hpp>
#include <category/execution/monad/graph_eval/graphcode.hpp>
#include <category/execution/monad/graph_eval/references.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>

#include <cstdint>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

class ScalarEval
{
    size_t n_inputs_;
    std::array<Tensor const *, MAX_SCALAR_INPUTS> const &inputs_;
    uint8_t const *code_;

public:
    ScalarEval(
        size_t n_inputs,
        std::array<Tensor const *, MAX_SCALAR_INPUTS> const &inputs,
        uint8_t const *const code)
        : n_inputs_(n_inputs)
        , inputs_(inputs)
        , code_(code)
    {
    }

    // `out` must be an arena tensor: run may write past its last element, up
    // to its size rounded up to a multiple of TENSOR_DATA_ALIGNMENT (64)
    Result<uint8_t const *> run(Tensor const &out);
};

MONAD_GRAPH_EVAL_NAMESPACE_END
