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

#include <category/core/int.hpp>
#include <category/vm/utils/evm-as/kernel-builder.hpp>

#include <test/vm/micro_benchmarks/benchmark_builder_data.hpp>

#include <random>

namespace monad::vm::micro_benchmarks
{
    inline BenchmarkBuilderData mul_benchmark()
    {
        // Both sequences consume one calldata word and push one result.
        // The native emitter inlines multiplication by 3 and shifts for 4.
        return {
            .title = "MUL by literal, random input",
            .num_inputs = 1,
            .has_output = true,
            .iteration_count = 10,
            .subject_seqs = {
                BenchmarkSequence{}.push(3).mul(),
                BenchmarkSequence{}.push(4).mul()}};
    }

    inline std::vector<uint8_t> mul_benchmark_calldata(size_t const num_inputs)
    {
        using utils::evm_as::KernelBuilder;

        auto const words_per_batch =
            KernelBuilder<BenchmarkTraits>::get_max_stack_values(num_inputs);
        auto const input_size = 10 * words_per_batch * 32;
        // The latency kernel requires calldata to extend past its last batch.
        std::vector<uint8_t> calldata(input_size + 32);
        std::mt19937_64 random{};
        for (size_t i = 0; i < input_size; i += 32) {
            store_be(
                &calldata[i],
                uint256_t{random(), random(), random(), random()});
        }
        return calldata;
    }
}
