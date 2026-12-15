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

#include <category/core/int.hpp>
#include <category/vm/compiler/ir/x86.hpp>
#include <category/vm/compiler/ir/x86/types.hpp>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/runtime/allocator.hpp>

#include <test/vm/micro_benchmarks/mul_benchmark.hpp>
#include <test/vm/utils/evm-as_utils.hpp>

#include <asmjit/core/jit_runtime.h>
#include <gtest/gtest.h>

#include <array>
#include <limits>
#include <memory>

using namespace monad;
using namespace monad::vm;

TEST(MulBenchmark, DynamicInputsAndProducts)
{
    using namespace micro_benchmarks;
    using KB = utils::evm_as::KernelBuilder<BenchmarkTraits>;
    using compiler::EvmOpCode;

    auto const benchmark = mul_benchmark();
    ASSERT_EQ(benchmark.num_inputs, 1);
    ASSERT_TRUE(benchmark.has_output);
    ASSERT_EQ(benchmark.subject_seqs.size(), 2);

    auto const raw = mul_benchmark_calldata(benchmark.num_inputs);
    auto const words_per_batch = KB::get_max_stack_values(benchmark.num_inputs);
    auto const word_count =
        KB::get_sequence_repetition_count(benchmark.num_inputs, raw.size());
    ASSERT_GE(word_count, words_per_batch);
    ASSERT_EQ(raw.size(), (word_count + 1) * 32);
    auto const input = [&](size_t const i) {
        return load_be_unsafe<uint256_t>(&raw[32 * i]);
    };
    EXPECT_NE(input(0), input(1));
    EXPECT_NE(input(0)[3], 0);

    auto const throughput = test::to_throughput_calldata<BenchmarkTraits>(
        benchmark.num_inputs, raw);
    auto const jit = std::make_shared<asmjit::JitRuntime>();
    auto const stack = runtime::EvmStackAllocator{0}.allocate();

    std::array<uint8_t, 2> const multipliers{3, 4};
    for (size_t subject = 0; subject < multipliers.size(); ++subject) {
        auto const multiplier = multipliers[subject];
        SCOPED_TRACE(static_cast<unsigned>(multiplier));
        auto const &sequence = benchmark.subject_seqs[subject];

        std::vector<uint8_t> bytecode;
        utils::evm_as::compile(sequence, bytecode);
        EXPECT_EQ(
            bytecode,
            (std::vector<uint8_t>{
                EvmOpCode::PUSH1, multiplier, EvmOpCode::MUL}));

        auto const latency = test::to_latency_calldata(
            sequence, benchmark.num_inputs, throughput);
        ASSERT_EQ(latency.size(), raw.size());
        uint256_t previous_product{};
        for (size_t i = 0; i < word_count; ++i) {
            auto const x = input(i);
            auto const offset = (i / words_per_batch * words_per_batch +
                                 words_per_batch - 1 - i % words_per_batch) *
                                32;
            ASSERT_EQ(load_be_unsafe<uint256_t>(&throughput[offset]), x);
            ASSERT_EQ(
                load_be_unsafe<uint256_t>(&latency[offset]),
                x ^ previous_product);
            previous_product = x * uint256_t{multiplier};
        }

        // Store the final product in the returned memory in both kernel shapes.
        KB observed;
        observed.append(sequence).dup1().push(KB::free_memory_start).mstore();
        for (bool const dependent : {false, true}) {
            SCOPED_TRACE(dependent);
            KB kernel;
            if (dependent) {
                kernel.latency(observed, benchmark.num_inputs);
            }
            else {
                kernel.throughput(
                    observed, benchmark.num_inputs, benchmark.has_output);
            }

            bytecode.clear();
            utils::evm_as::compile(kernel, bytecode);
            auto const native = compiler::native::compile<BenchmarkTraits>(
                jit,
                bytecode.data(),
                interpreter::code_size_t::unsafe_from(
                    static_cast<uint32_t>(bytecode.size())),
                {.max_code_size_offset = interpreter::code_size_t::max()});
            ASSERT_NE(native->entrypoint(), nullptr);

            auto const &calldata = dependent ? latency : throughput;
            test::TestContext ctx;
            ctx->gas_remaining = std::numeric_limits<int64_t>::max();
            ctx->env.input_data = calldata.data();
            ctx->env.input_data_size = static_cast<uint32_t>(calldata.size());
            native->entrypoint()(&*ctx, stack.get());

            ASSERT_EQ(ctx->result.status, runtime::StatusCode::Success);
            ASSERT_EQ(
                load_le<uint256_t>(ctx->result.offset), KB::free_memory_start);
            ASSERT_EQ(
                load_le<uint256_t>(ctx->result.size),
                KB::resulting_memory_size);
            EXPECT_EQ(
                load_be_unsafe<uint256_t>(
                    &ctx->memory.data[KB::free_memory_start]),
                previous_product);
        }
    }
}
