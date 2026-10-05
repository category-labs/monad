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

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/likely.h>
#include <category/core/math.hpp>
#include <category/execution/ethereum/core/contract/abi_decode.hpp>
#include <category/execution/ethereum/core/contract/abi_decode_error.hpp>
#include <category/execution/ethereum/core/contract/big_endian.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/constants.hpp>
#include <category/execution/monad/graph_eval/graph.hpp>
#include <category/execution/monad/graph_eval/graph_eval.hpp>
#include <category/execution/monad/graph_eval/graph_eval_error.hpp>
#include <category/execution/monad/graph_eval/lite.hpp>
#include <category/execution/monad/graph_eval/scalar.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/vm/evm/explicit_traits.hpp>

#include <category/execution/ethereum/core/contract/abi_encode.hpp>
#include <category/execution/ethereum/core/contract/abi_signatures.hpp>
// TODO: delete this include, for the timing log
#include <category/execution/ethereum/core/contract/events.hpp>

#include <boost/outcome/try.hpp>

#include <algorithm>
#include <array>
#include <chrono> // TODO: delete this
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <span>
#include <utility>
#include <vector>

#include <sys/mman.h>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN

//
// Function Selectors
//

struct PrecompileSelector
{
    static constexpr uint32_t EVAL_GRAPH = abi_encode_selector(
        "evalGraph(address,((uint8,uint16[]),uint8,bytes)[])");
};

//
// Gas costs (dummy)
//

// TODO: charge for reading tensors by reference
constexpr uint64_t EVAL_GRAPH_COST = 100;
constexpr uint64_t FALLBACK_COST = 100;

//
// Timing log (TODO: delete this section)
//

// TODO: delete this. For the testnet only: each successful evalGraph call emits
// GraphEvalTiming(address indexed graph, uint64 eval_ns, uint64 total_ns), so
// that clients can estimate gas from real transactions' receipts. eval_ns is
// Lite's construction and run, and total_ns is the whole of
// precompile_eval_graph up to the log. The times differ between runs, and so
// do the receipts, so this only works on a network with one executing node
constexpr bytes32_t GRAPH_EVAL_TIMING_SIGNATURE =
    abi_encode_event_signature("GraphEvalTiming(address,uint64,uint64)");
static_assert(
    GRAPH_EVAL_TIMING_SIGNATURE ==
    0x7737cb10979e0700f376e756c97666098379749662fe6a8bdb201af852d0f2f1_bytes32);

// TODO: delete this. The nanoseconds since `start`, for the timing log
uint64_t nanoseconds_since(std::chrono::steady_clock::time_point const start)
{
    return static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(
            std::chrono::steady_clock::now() - start)
            .count());
}

// TODO: delete this. Emits the timing log, as the staking precompile emits its
// events. A call that fails reverts, and its log with it
void emit_timing_log(
    State &state, CallTracerBase &call_tracer, Address const &graph_address,
    uint64_t const eval_ns, uint64_t const total_ns)
{
    auto const log = EventBuilder(GRAPH_EVAL_CA, GRAPH_EVAL_TIMING_SIGNATURE)
                         .add_topic(abi_encode_address(graph_address))
                         .add_data(abi_encode_uint(u64_be{eval_ns}))
                         .add_data(abi_encode_uint(u64_be{total_ns}))
                         .build();
    state.store_log(log);
    call_tracer.on_log(log);
}

//
// Limits
//

constexpr uint64_t MAX_INPUTS = 16;

// ABI-decode tail(T[]), for a dynamic tuple type T: a 256-bit length, then
// each element's offset from the end of the length, then the elements, which
// `decode` reads. They're read in place, so only the canonical layout is
// accepted, each element right after the one before
template <typename T, size_t max_length>
Result<std::vector<T>> abi_decode_dynamic_array_tail(
    byte_string_view &input, Result<T> (*const decode)(byte_string_view &))
{
    BOOST_OUTCOME_TRY(auto const length_be, abi_decode_fixed<u256_be>(input));
    auto const length_256 = length_be.native();
    if (length_256.as_words()[1] || length_256.as_words()[2] ||
        length_256.as_words()[3]) {
        return GraphEvalError::ArityError;
    }
    auto const length = length_256.as_words()[0];
    if (length > max_length) {
        return GraphEvalError::ArityError;
    }

    byte_string_view const elements = input;
    std::array<u256_be, max_length> offsets{};
    for (size_t i = 0; i < length; i++) {
        BOOST_OUTCOME_TRY(offsets[i], abi_decode_fixed<u256_be>(input));
    }

    std::vector<T> result;
    result.reserve(length);
    for (size_t i = 0; i < length; i++) {
        if (offsets[i].native() != elements.size() - input.size()) {
            return GraphEvalError::InvalidInput;
        }
        BOOST_OUTCOME_TRY(auto const element, decode(input));
        result.push_back(element);
    }
    return result;
}

// Thread-local memory arena, and, allocated with it, the register file Lite's
// Scalar nodes use and Lite's table of node addresses
struct ThreadArena
{
    uint8_t *const data;
    std::unique_ptr<ScalarRegisterFile> const registers;
    // Grown to the largest graph's node count, and kept
    std::vector<uint8_t *> addresses;

    ThreadArena()
        : data(allocate_arena())
        , registers(std::make_unique<ScalarRegisterFile>())
    {
    }

    ~ThreadArena()
    {
        std::free(data);
    }

    ThreadArena(ThreadArena const &) = delete;
    ThreadArena &operator=(ThreadArena const &) = delete;
};

ThreadArena &thread_arena()
{
    thread_local ThreadArena arena;
    return arena;
}

// Runs the graph in `graph_address`'s code on `inputs` in Lite, in the thread's
// arena. TODO: delete this: `eval_ns` gets the time Lite takes, from its
// construction to the end of its run, for the timing log
Result<GraphOutputs> run_graph(
    State &state, Address const &graph_address,
    std::span<TensorInput const> const inputs, uint64_t &eval_ns)
{
    // Get a hold of the graphcode
    auto const code = state.read_code(state.get_code_hash(graph_address));
    auto const &graphcode{code->intercode()->graphcode()};
    if (!graphcode) {
        // If the graphcode isn't available, this means we're trying to
        // execute code that wasn't a graph at all.
        return GraphEvalError::GraphValidationError;
    }
    // TODO: delete eval_start, outputs and eval_ns, and return lite.run()
    // directly
    auto const eval_start = std::chrono::steady_clock::now();
    ThreadArena &arena = thread_arena();
    if (arena.addresses.size() < graphcode->n_nodes()) {
        arena.addresses.resize(graphcode->n_nodes());
    }
    Lite lite{
        *graphcode,
        state,
        inputs,
        arena.data,
        arena.addresses,
        *arena.registers};
    auto outputs = lite.run();
    eval_ns = nanoseconds_since(eval_start);
    return outputs;
}

// abi.encode(tensors), as Solidity returns a Tensor[]: the offset of the
// array, its length, each tensor's offset from the end of the length, then the
// tensors, each with its elements big-endian. Each offset is filled in once its
// tensor's place is known
byte_string abi_encode_tensors(std::span<Tensor const> const tensors)
{
    // Header: [ array offset | array size |
    //          tensor0 offset | tensor1 offset |
    size_t total = 32 * (2 + tensors.size());
    // Per tensor: [ type offset | data offset | dtype | dims offset | rank |
    //               dim0 | dim1 | ... | data size | data, padded to words ]
    for (Tensor const &tensor : tensors) {
        total += 32 * (2 + 2 + 1 + size_t{tensor.type().shape().rank()} + 1) +
                 32 * ((tensor.type().size_bytes() + 31) / 32);
    }
    byte_string output;
    output.reserve(total);
    output += abi_encode_uint(u64_be{32});
    output += abi_encode_uint(u64_be{tensors.size()});
    size_t const elements_start = output.size();
    output.append(32 * tensors.size(), 0);
    for (size_t i = 0; i < tensors.size(); i++) {
        bytes32_t const offset =
            abi_encode_uint(u64_be{output.size() - elements_start});
        std::memcpy(
            output.data() + elements_start + 32 * i,
            offset.bytes,
            sizeof(offset.bytes));
        abi_append_tensor(tensors[i], output);
    }
    MONAD_DEBUG_ASSERT(output.size() == total);
    return output;
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

uint8_t *allocate_arena()
{
    // The x86-64 huge page size
    constexpr size_t HUGE_PAGE_SIZE = size_t{2} << 20;
    static_assert(ARENA_SIZE % HUGE_PAGE_SIZE == 0);
    static_assert(HUGE_PAGE_SIZE % TENSOR_DATA_ALIGNMENT == 0);
    auto *const data =
        static_cast<uint8_t *>(std::aligned_alloc(HUGE_PAGE_SIZE, ARENA_SIZE));
    MONAD_ASSERT(data != nullptr);
    // Only a hint: if it fails, or transparent huge pages are off, the arena
    // keeps 4 KiB pages
    (void)madvise(data, ARENA_SIZE, MADV_HUGEPAGE);
    return data;
}

GraphEvalContract::GraphEvalContract(State &state, CallTracerBase &tracer, bool)
    : state_{state}
    , call_tracer_{tracer}
{
}

template <Traits traits>
std::pair<GraphEvalContract::PrecompileFunc, uint64_t>
GraphEvalContract::precompile_dispatch(byte_string_view &input)
{
    if (MONAD_UNLIKELY(input.size() < 4)) {
        return {&GraphEvalContract::precompile_fallback, FALLBACK_COST};
    }

    auto const signature = load_be_unsafe<uint32_t>(input.substr(0, 4).data());
    input.remove_prefix(4);

    switch (signature) {
    case PrecompileSelector::EVAL_GRAPH:
        return {
            &GraphEvalContract::precompile_eval_graph<traits>, EVAL_GRAPH_COST};
    default:
        return {&GraphEvalContract::precompile_fallback, FALLBACK_COST};
    }
}

EXPLICIT_MONAD_TRAITS(GraphEvalContract::precompile_dispatch);

Result<void> function_not_payable(uint256_be_t const &value)
{
    bool const all_zero = std::all_of(
        value.bytes,
        value.bytes + sizeof(uint256_be_t),
        [](uint8_t const byte) { return byte == 0; });

    if (MONAD_UNLIKELY(!all_zero)) {
        return GraphEvalError::ValueNonZero;
    }
    return outcome::success();
}

// evalGraph(address graph, TensorInput[] inputs) returns (Tensor[] outputs)
template <Traits traits>
Result<byte_string> GraphEvalContract::precompile_eval_graph(
    byte_string_view input, CallContext const &call)
{
    // TODO: delete this, for the timing log
    auto const call_start = std::chrono::steady_clock::now();
    BOOST_OUTCOME_TRY(function_not_payable(call.value));

    // Static: read GraphRef
    BOOST_OUTCOME_TRY(
        auto const graph_address, abi_decode_fixed_checked<Address>(input));

    // Dynamic: read head(TensorInput[]), the offset of its tail, which the
    // canonical encoding puts right after the two head words
    BOOST_OUTCOME_TRY(auto const inputs_head, abi_decode_fixed<u256_be>(input));
    if (inputs_head.native() != 2 * 32) {
        return GraphEvalError::InvalidInput;
    }

    BOOST_OUTCOME_TRY(
        auto inputs,
        (abi_decode_dynamic_array_tail<TensorInput, MAX_INPUTS>(
            input, abi_decode_tensor_input)));

    // The tails are read in place, in order, so the canonical encoding ends
    // where the last input's payload, with its padding, ends, or after the
    // array's length if there are no inputs
    if (MONAD_UNLIKELY(!input.empty())) {
        return GraphEvalError::InvalidInput;
    }

    // TODO: delete eval_ns, the argument to run_graph, encoded and the timing
    // log, and return abi_encode_tensors's result directly
    uint64_t eval_ns = 0;
    BOOST_OUTCOME_TRY(
        auto const outputs, run_graph(state_, graph_address, inputs, eval_ns));
    auto encoded = abi_encode_tensors({outputs.begin(), outputs.end()});
    emit_timing_log(
        state_,
        call_tracer_,
        graph_address,
        eval_ns,
        nanoseconds_since(call_start));
    return encoded;
}

EXPLICIT_MONAD_TRAITS_MEMBER(GraphEvalContract::precompile_eval_graph);

Result<byte_string> GraphEvalContract::precompile_fallback(
    byte_string_view const, CallContext const &)
{
    return GraphEvalError::MethodNotSupported;
}

MONAD_GRAPH_EVAL_NAMESPACE_END
