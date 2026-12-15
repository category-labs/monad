// Copyright (C) 2025 Category Labs, Inc.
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

#include <category/vm/evm/traits.hpp>
#include <category/vm/utils/evm-as/builder.hpp>

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace monad::vm::micro_benchmarks
{
    using BenchmarkTraits = EvmTraits<EvmRevision::Osaka>;

    using BenchmarkSequence = utils::evm_as::EvmBuilder<BenchmarkTraits>;

    struct BenchmarkBuilderData
    {
        std::string title;
        size_t num_inputs;
        bool has_output;
        size_t iteration_count;
        std::optional<BenchmarkSequence> baseline_seq = std::nullopt;
        std::vector<BenchmarkSequence> subject_seqs;
        std::optional<std::vector<BenchmarkSequence>> effect_free_subject_seqs =
            std::nullopt;
    };
}
