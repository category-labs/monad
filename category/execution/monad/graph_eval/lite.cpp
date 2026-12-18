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

#include "category/execution/monad/graph_eval/references.hpp"
#include "category/execution/monad/graph_eval/scalar.hpp"
#include "category/execution/monad/graph_eval/simd.hpp"
#include <boost/outcome/success_failure.hpp>
#include <category/core/assert.h>
#include <category/core/likely.h>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/constants.hpp>
#include <category/execution/monad/graph_eval/fixed_point.hpp>
#include <category/execution/monad/graph_eval/graph_eval_error.hpp>
#include <category/execution/monad/graph_eval/graphcode.hpp>
#include <category/execution/monad/graph_eval/lite.hpp>
#include <category/execution/monad/graph_eval/matmul.hpp>
#include <category/execution/monad/graph_eval/matmul/matmul_16.hpp>
#include <category/execution/monad/graph_eval/matmul/matmul_32.hpp>
#include <category/execution/monad/graph_eval/matmul/matmul_8.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/unaligned.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <immintrin.h>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN

struct TransposeSplit
{
    uint64_t outer;
    uint64_t a;
    uint64_t middle;
    uint64_t b;
    uint64_t inner;
};

// x's element (o, i, m, j, k) is out's (o, j, m, i, k). For each o, j and m,
// out's elements for every i and k are contiguous, and x's are `a` blocks of
// inner contiguous elements, middle * b * inner elements apart: each block is
// copied whole, or, for inner 1, as one element. E is an unsigned type of the
// element's size
template <typename E>
void transpose_elements(
    uint8_t const *const x_bytes, uint8_t *const out_bytes,
    TransposeSplit const &s)
{
    auto const *const x = as_elements<E>(x_bytes);
    E *const out = reinterpret_cast<E *>(out_bytes);
    uint64_t const step = s.middle * s.b * s.inner;
    for (uint64_t o = 0; o < s.outer; o++) {
        for (uint64_t j = 0; j < s.b; j++) {
            for (uint64_t m = 0; m < s.middle; m++) {
                E *const dst =
                    out + ((o * s.b + j) * s.middle + m) * s.a * s.inner;
                auto const *const src =
                    x + ((o * s.a * s.middle + m) * s.b + j) * s.inner;
                if (s.inner == 1) {
                    for (uint64_t i = 0; i < s.a; i++) {
                        dst[i] = src[i * step];
                    }
                }
                else {
                    for (uint64_t i = 0; i < s.a; i++) {
                        std::memcpy(
                            dst + i * s.inner,
                            src + i * step,
                            s.inner * sizeof(E));
                    }
                }
            }
        }
    }
}

// TODO: revisit this, as it can probably be done faster with SIMD block
// transposes
void transpose(
    TensorType const &in_type, uint8_t const *in_data, size_t const axis0,
    size_t const axis1, uint8_t *out)
{
    if (axis0 == axis1) {
        std::memcpy(out, in_data, in_type.size_bytes());
        return;
    }
    size_t const lo = std::min(axis0, axis1);
    size_t const hi = std::max(axis0, axis1);
    auto const &dims = in_type.shape().dimensions();
    TransposeSplit s{1, dims[lo], 1, dims[hi], 1};
    for (size_t d = 0; d < lo; d++) {
        s.outer *= dims[d];
    }
    for (size_t d = lo + 1; d < hi; d++) {
        s.middle *= dims[d];
    }
    for (size_t d = hi + 1; d < in_type.shape().rank(); d++) {
        s.inner *= dims[d];
    }
    switch (dtype_size(in_type.dtype())) {
    case 1:
        return transpose_elements<uint8_t>(in_data, out, s);
    case 2:
        return transpose_elements<uint16_t>(in_data, out, s);
    case 4:
        return transpose_elements<uint32_t>(in_data, out, s);
    case 8:
        return transpose_elements<uint64_t>(in_data, out, s);
    default:
        MONAD_ABORT();
    }
}

struct AxisSplit
{
    uint64_t outer;
    uint64_t length;
    uint64_t inner;
};

// TODO: revisit this
[[gnu::always_inline]]
inline AxisSplit split_at(Shape const &shape, size_t const axis)
{
    AxisSplit split{1, shape.dimensions()[axis], 1};
    for (size_t d = 0; d < axis; d++) {
        split.outer *= shape.dimensions()[d];
    }
    for (size_t d = axis + 1; d < shape.rank(); d++) {
        split.inner *= shape.dimensions()[d];
    }
    return split;
}

// TODO: revisit this
Result<void>
gather(Tensor const &x, Tensor const &indices, size_t const axis, Tensor &out)
{
    size_t const elt_size = dtype_size(x.type().dtype());
    AxisSplit const xs = split_at(x.type().shape(), axis);
    uint64_t const slice_width = xs.inner * elt_size;
    uint64_t const count = indices.type().shape().size();
    uint8_t const *const x_data = x.data();
    uint8_t *const out_data = out.data();
    return visit_dtype(
        indices.type().dtype(), [&]<typename I>() -> Result<void> {
            auto const *const index = as_elements<I>(indices.data());
            for (uint64_t k = 0; k < count; k++) {
                if (std::cmp_less(I{index[k]}, 0) ||
                    std::cmp_greater_equal(I{index[k]}, xs.length)) {
                    return GraphEvalError::IndexError;
                }
            }
            for (uint64_t o = 0; o < xs.outer; o++) {
                for (uint64_t k = 0; k < count; k++) {
                    // Checked to be in [0, length) above
                    auto const i = static_cast<uint64_t>(
                        static_cast<std::make_unsigned_t<I>>(I{index[k]}));

                    size_t j = 0;
                    uint8_t const *const src =
                        x_data + (o * xs.length + i) * slice_width;
                    uint8_t *const dst =
                        out_data + (o * count + k) * slice_width;
                    // GCC won't inline a call to std::memcpy here
                    while (j + VECTOR_WIDTH <= slice_width) {
                        __m512i vec = _mm512_loadu_si512(src + j);
                        _mm512_storeu_si512(dst + j, vec);
                        j += VECTOR_WIDTH;
                    }
                    while (j < slice_width) {
                        dst[j] = src[j];
                        j += 1;
                    }
                }
            }
            return outcome::success();
        });
}

// out[i] = f(prev[i], x[i]): a row of CumSum, from the row before
template <typename T, typename F>
[[gnu::noinline]] void combine_row(
    T const *__restrict const prev, unaligned_t<T> const *__restrict const x,
    T *__restrict const out, uint64_t const n, F const f)
{
    for (uint64_t i = 0; i < n; i++) {
        out[i] = f(prev[i], T{x[i]});
    }
}

// acc[i] = f(acc[i], x[i]): a row into a reduction's result
template <typename T, typename F>
[[gnu::noinline]] void accumulate_row(
    T *__restrict const acc, unaligned_t<T> const *__restrict const x,
    uint64_t const n, F const f)
{
    for (uint64_t i = 0; i < n; i++) {
        acc[i] = f(acc[i], T{x[i]});
    }
}

// TODO: revisit this
void cumsum(Tensor const &x, size_t const axis, Tensor &out)
{
    AxisSplit const s = split_at(x.type().shape(), axis);
    // Always do the addition as unsigned
    visit_dtype(as_unsigned(x.type().dtype()), [&]<typename T>() {
        auto const *const xs = as_elements<T>(x.data());
        T *const outs = reinterpret_cast<T *>(out.data());
        for (uint64_t o = 0; o < s.outer; o++) {
            for (uint64_t r = 0; r < s.length; r++) {
                uint64_t const at = (o * s.length + r) * s.inner;
                if (r == 0) {
                    std::memcpy(outs + at, xs + at, s.inner * sizeof(T));
                }
                else {
                    combine_row(
                        outs + at - s.inner,
                        xs + at,
                        outs + at,
                        s.inner,
                        [](T x, T y) -> T { return x + y; });
                }
            }
        }
    });
}

// TODO: revisit this
void concat(
    size_t n_inputs,
    std::array<TensorType const *, MAX_CONCAT_INPUTS> const &input_types,
    std::array<uint8_t const *, MAX_CONCAT_INPUTS> const &inputs,
    size_t const axis, TensorType const &out_type, uint8_t *out)
{
    size_t const size = dtype_size(out_type.dtype());
    AxisSplit const s = split_at(out_type.shape(), axis);
    for (uint64_t o = 0; o < s.outer; o++) {
        for (size_t i = 0; i < n_inputs; i++) {
            uint64_t const block =
                uint64_t{input_types[i]->shape().dimensions()[axis]} * s.inner *
                size;
            std::memcpy(out, inputs[i] + o * block, block);
            out += block;
        }
    }
}

// TODO: revisit this
template <typename T, typename F>
[[gnu::noinline]] T reduce_contiguous(
    unaligned_t<T> const *__restrict const x, uint64_t const n, F const f)
{
    constexpr size_t L = sizeof(__m512i) / sizeof(T);
    uint64_t i = 0;
    T result = x[0];
    if (sizeof(T) == 8 && n >= 2 * L) {
        T lanes[L];
        for (size_t j = 0; j < L; j++) {
            lanes[j] = x[j];
        }
        for (i = L; i + L <= n; i += L) {
            for (size_t j = 0; j < L; j++) {
                lanes[j] = f(lanes[j], T{x[i + j]});
            }
        }
        result = lanes[0];
        for (size_t j = 1; j < L; j++) {
            result = f(result, lanes[j]);
        }
    }
    else {
        i = 1;
    }
    for (; i < n; i++) {
        result = f(result, T{x[i]});
    }
    return result;
}

// TODO: revisit this
template <typename F>
void reduce(Tensor const &x, size_t const axis, Tensor &out, F const f)
{
    AxisSplit const s = split_at(x.type().shape(), axis);
    visit_dtype(x.type().dtype(), [&]<typename T>() {
        auto const *const xs = as_elements<T>(x.data());
        T *const outs = reinterpret_cast<T *>(out.data());
        for (uint64_t o = 0; o < s.outer; o++) {
            auto const *const rows = xs + o * s.length * s.inner;
            T *const result = outs + o * s.inner;
            if (s.inner == 1) {
                *result = reduce_contiguous<T>(rows, s.length, f);
                continue;
            }
            std::memcpy(result, rows, s.inner * sizeof(T));
            for (uint64_t r = 1; r < s.length; r++) {
                accumulate_row(result, rows + r * s.inner, s.inner, f);
            }
        }
    });
}

// TODO: revisit this
template <typename Better>
void arg_extreme(
    Tensor const &x, size_t const axis, Tensor &out, Better const better)
{
    AxisSplit const s = split_at(x.type().shape(), axis);
    visit_dtype(x.type().dtype(), [&]<typename T>() {
        auto const *const xs = as_elements<T>(x.data());
        auto *const outs = reinterpret_cast<uint16_t *>(out.data());
        for (uint64_t o = 0; o < s.outer; o++) {
            auto const *const rows = xs + o * s.length * s.inner;
            uint16_t *const best = outs + o * s.inner;
            if (s.inner == 1) {
                uint64_t index = 0;
                T value = rows[0];
                for (uint64_t r = 1; r < s.length; r++) {
                    if (better(T{rows[r]}, value)) {
                        index = r;
                        value = rows[r];
                    }
                }
                *best = static_cast<uint16_t>(index);
                continue;
            }
            std::memset(best, 0, s.inner * sizeof(uint16_t));
            for (uint64_t r = 1; r < s.length; r++) {
                auto const *const row = rows + r * s.inner;
                for (uint64_t k = 0; k < s.inner; k++) {
                    T const current = rows[uint64_t{best[k]} * s.inner + k];
                    if (better(T{row[k]}, current)) {
                        best[k] = static_cast<uint16_t>(r);
                    }
                }
            }
        }
    });
}

// Each runs op Op's node `output_id`, whose params start at `code`, and moves
// `code` past them. An op that gets arena memory of its own has it in
// `addresses` already; a Literal and a Reshape set their own address there
template <Opcode Op>
GraphEvalError eval_op(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id);

template <>
GraphEvalError eval_op<Opcode::Literal>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    skip<OpParams<Opcode::Literal>>(code);
    // In place: its data in the code, which only a node's own op would write
    addresses[output_id] = const_cast<uint8_t *>(code);
    auto const &tensor_type = graphcode.node_type(output_id);
    skip_bytes(code, tensor_type.size_bytes());
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::TensorRef>(
    State &state, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    skip<TensorType>(code);
    auto const address = take<Address>(code);
    auto const offset = take<uint32_t>(code);
    CodeRef const ref{address, offset};
    Tensor out{graphcode.node_type(output_id), addresses[output_id]};
    return load_code_tensor(state, ref, out);
}

template <>
GraphEvalError eval_op<Opcode::Reshape>(
    State &, Graphcode const &, uint8_t const *&code, uint8_t **addresses,
    node_id_t output_id)
{
    skip<Shape>(code);
    // A view of its input's data
    addresses[output_id] = addresses[take<node_id_t>(code)];
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::Transpose>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis0 = take<uint8_t>(code);
    auto const axis1 = take<uint8_t>(code);
    auto const input_id = take<node_id_t>(code);
    transpose(
        graphcode.node_type(input_id),
        addresses[input_id],
        axis0,
        axis1,
        addresses[output_id]);
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::Concat>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    size_t const n_inputs = take<uint8_t>(code);
    std::array<TensorType const *, MAX_CONCAT_INPUTS> input_types;
    std::array<uint8_t const *, MAX_CONCAT_INPUTS> inputs;
    for (size_t i = 0; i < n_inputs; i++) {
        auto const input_id = take<node_id_t>(code);
        input_types[i] = &graphcode.node_type(input_id);
        inputs[i] = addresses[input_id];
    }
    concat(
        n_inputs,
        input_types,
        inputs,
        axis,
        graphcode.node_type(output_id),
        addresses[output_id]);
    return GraphEvalError::Success;
}

[[gnu::always_inline]]
inline Tensor take_input_tensor(
    Graphcode const &graphcode, uint8_t const *&code,
    uint8_t *const *const addresses)
{
    auto const id = take<node_id_t>(code);
    return Tensor{graphcode.node_type(id), addresses[id]};
}

[[gnu::always_inline]]
inline Tensor output_tensor(
    Graphcode const &graphcode, node_id_t const id,
    uint8_t *const *const addresses)
{
    return Tensor{graphcode.node_type(id), addresses[id]};
}

template <>
GraphEvalError eval_op<Opcode::QMatMul>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const bits = take<uint8_t>(code);
    skip<Dtype>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto const y = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    // The validator allows only the outputs and shifts the matmul_N kernels
    // take (MIP_SPEC_CHANGES.md item 10), so the input width picks the
    // kernel. 64-bit inputs go to qmatmul.
    switch (dtype_size(x.type().dtype())) {
    case 1:
        matmul_8(x, y, out, bits);
        break;
    case 2:
        matmul_16(x, y, out, bits);
        break;
    case 4:
        matmul_32(x, y, out, bits);
        break;
    default:
        qmatmul(x, y, bits, out);
        break;
    }
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::CumSum>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    cumsum(x, axis, out);
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ArgMin>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    arg_extreme(x, axis, out, [](auto const a, auto const b) { return a < b; });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ArgMax>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    arg_extreme(x, axis, out, [](auto const a, auto const b) { return a > b; });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ReduceSum>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    // Wrapping: added as the unsigned type, which, promoted to int below 32
    // bits, can't overflow in one addition
    reduce(x, axis, out, []<typename T>(T const a, T const b) {
        using U = std::make_unsigned_t<T>;
        return static_cast<T>(static_cast<U>(a) + static_cast<U>(b));
    });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ReduceMax>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    reduce(x, axis, out, [](auto const a, auto const b) {
        return std::max(a, b);
    });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::Gather>(
    State &, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t **addresses, node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, addresses);
    auto const indices = take_input_tensor(graphcode, code, addresses);
    auto out = output_tensor(graphcode, output_id, addresses);
    // An index out of range is gather's only error
    if (MONAD_UNLIKELY(gather(x, indices, axis, out).has_error())) {
        return GraphEvalError::IndexError;
    }
    return GraphEvalError::Success;
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

[[gnu::always_inline]]
inline Tensor Lite::node(node_id_t id) const
{
    return Tensor{graphcode_.node_type(id), addresses_[id]};
}

[[gnu::always_inline]]
inline uint8_t *Lite::allocate(uint64_t const bytes)
{
    uint8_t *const data = top_;
    top_ += arena_bytes(bytes);
    MONAD_DEBUG_ASSERT(top_ <= arena_ + ARENA_SIZE);
    return data;
}

Result<void> Lite::load_inputs()
{
    if (inputs_.size() != graphcode_.n_inputs()) {
        return GraphEvalError::ArityError;
    }
    for (size_t i = 0; i < inputs_.size(); i++) {
        TensorType const &expected = graphcode_.node_type(i);
        if (inputs_[i].type.dtype() != expected.dtype()) {
            return GraphEvalError::TypeError;
        }
        if (inputs_[i].type.shape() != expected.shape()) {
            return GraphEvalError::ShapeError;
        }
    }

    for (size_t i = 0; i < inputs_.size(); i++) {
        TensorInput const &input = inputs_[i];
        addresses_[i] = allocate(input.type.size_bytes());
        Tensor tensor = node(static_cast<node_id_t>(i));
        if (auto const *const data =
                std::get_if<byte_string_view>(&input.source)) {
            copy_elements(
                input.type.dtype(), ByteOrder::BigEndian, *data, tensor.data());
        }
        else if (auto const *const ref = std::get_if<CodeRef>(&input.source)) {
            auto result = load_code_tensor(state_, *ref, tensor);
            if (result != GraphEvalError::Success) {
                return result;
            }
        }
    }
    return outcome::success();
}

Lite::Lite(
    Graphcode const &graphcode, State &state,
    std::span<TensorInput const> inputs, uint8_t *arena,
    std::span<uint8_t *> const addresses, ScalarRegisterFile &registers)
    : graphcode_(graphcode)
    , state_(state)
    , inputs_(inputs)
    , arena_(arena)
    , addresses_(addresses.data())
    , registers_(registers)
    , top_(arena_)
{
    // An entry for every node, which the validator numbers
    MONAD_ASSERT(addresses.size() >= graphcode.n_nodes());
}

GraphEvalError
Lite::run_ops(uint8_t const *&code, size_t id, size_t const n_ops)
{
    for (size_t i = 0; i < n_ops; i++, id++) {
        auto const output_id = static_cast<node_id_t>(id);
        auto const opcode = take<Opcode>(code);
        auto const result =
            visit_op(opcode, [&]<Opcode Op>() -> GraphEvalError {
                if constexpr (Op == Opcode::Loop) {
                    // Only at the top level: the validator rejects nested
                    // LOOPs
                    return run_loop(code, id);
                }
                else {
                    // A node gets memory the first time it runs, which in a
                    // body is the first iteration, and keeps it, unless it
                    // feeds a carried output and run_loop gave it a region
                    if constexpr (op_allocates<Op>) {
                        if (addresses_[output_id] == nullptr) {
                            addresses_[output_id] = allocate(
                                graphcode_.node_type(output_id).size_bytes());
                        }
                    }
                    // Only Scalar nodes use the register file
                    if constexpr (Op == Opcode::Scalar) {
                        return eval_scalar(
                            graphcode_,
                            code,
                            addresses_,
                            registers_,
                            output_id);
                    }
                    else {
                        return eval_op<Op>(
                            state_, graphcode_, code, addresses_, output_id);
                    }
                }
            });
        if (MONAD_UNLIKELY(result != GraphEvalError::Success)) {
            return result;
        }
    }
    return GraphEvalError::Success;
}

// The loop's memory, from the top of the arena: its index tensor, its
// regions, then the memory its body's other nodes get in the first iteration
// and keep. Each iteration, every carried slot fed by a body op gets a region
// of its size that no carried input points into, and each carried input then
// points to its slot's data, which no op copies. Afterwards, the extra
// output's data is moved down to where the loop's memory started, as the
// LOOP's value
GraphEvalError Lite::run_loop(uint8_t const *&code, size_t &id)
{
    size_t const k = id;
    auto const n = take<uint16_t>(code);
    size_t const n_inputs = take<uint8_t>(code);
    MONAD_DEBUG_ASSERT(n > 0);

    // Where each carried input points, and the region that's in, or -1. In
    // iteration 0, the LOOP's inputs, which aren't in one
    std::array<uint8_t *, MAX_LOOP_INPUTS> data{};
    std::array<int8_t, MAX_LOOP_INPUTS> region{};
    for (size_t j = 0; j < n_inputs; j++) {
        data[j] = addresses_[take<node_id_t>(code)];
        region[j] = -1;
    }
    // The carried outputs, which the loop's slots describe
    skip_bytes(code, n_inputs * sizeof(node_id_t));
    auto const extra_id = take<node_id_t>(code);
    size_t const n_ops = take<uint16_t>(code);
    uint8_t const *const body = code;
    size_t const first_body = k + 1 + n_inputs;
    size_t const value_id = first_body + n_ops;
    LoopSlot const *const slots = graphcode_.loop_slots() + loop_slot_;
    loop_slot_ += n_inputs;

    uint8_t *const loop_start = top_;
    uint8_t *const index = allocate(sizeof(uint16_t));
    addresses_[k] = index;
    // Regions 2j and 2j + 1 have slot j's rounded size
    std::array<uint64_t, 2 * MAX_LOOP_INPUTS> region_offsets{};
    uint64_t regions_bytes = 0;
    for (size_t j = 0; j < n_inputs; j++) {
        uint64_t const bytes =
            arena_bytes(graphcode_.node_type(k + 1 + j).size_bytes());
        region_offsets[2 * j] = regions_bytes;
        region_offsets[2 * j + 1] = regions_bytes + bytes;
        regions_bytes += 2 * bytes;
    }
    uint8_t *const regions = allocate(regions_bytes);

    for (uint16_t i = 0; i < n; i++) {
        std::memcpy(index, &i, sizeof(i));

        // The regions this iteration's carried inputs point into, which it
        // reads, so mustn't write
        uint32_t busy = 0;
        for (size_t j = 0; j < n_inputs; j++) {
            if (region[j] >= 0) {
                busy |= uint32_t{1} << region[j];
            }
        }
        // The next iteration's carried inputs: first, a free region for each
        // slot fed by a body op, which that op writes. The slots `node`
        // feeds share the region of the first of them
        std::array<uint8_t *, MAX_LOOP_INPUTS> next_data{};
        std::array<int8_t, MAX_LOOP_INPUTS> next_region{};
        for (size_t j = 0; j < n_inputs; j++) {
            LoopSlot const &slot = slots[j];
            if (slot.kind != LoopSlotKind::Op) {
                continue;
            }
            if (slot.from != j) {
                next_region[j] = next_region[slot.from];
                next_data[j] = next_data[slot.from];
                continue;
            }
            uint32_t const free = slot.fits & ~busy;
            MONAD_DEBUG_ASSERT(free != 0);
            auto const r = std::countr_zero(free);
            busy |= uint32_t{1} << r;
            next_region[j] = static_cast<int8_t>(r);
            next_data[j] = regions + region_offsets[static_cast<size_t>(r)];
            addresses_[slot.node] = next_data[j];
        }
        for (size_t j = 0; j < n_inputs; j++) {
            addresses_[k + 1 + j] = data[j];
        }

        code = body;
        auto const result = run_ops(code, first_body, n_ops);
        if (MONAD_UNLIKELY(result != GraphEvalError::Success)) {
            return result;
        }

        // Then the slots that take a carried input's data or a fixed node's,
        // from this iteration's arrays, all at once, since a slot may take
        // the input another slot replaces
        for (size_t j = 0; j < n_inputs; j++) {
            LoopSlot const &slot = slots[j];
            if (slot.kind == LoopSlotKind::Pass) {
                next_region[j] = region[slot.from];
                next_data[j] = data[slot.from];
            }
            else if (slot.kind == LoopSlotKind::Fixed) {
                next_region[j] = -1;
                next_data[j] = addresses_[slot.node];
            }
        }
        data = next_data;
        region = next_region;
    }

    // The extra output's data from the last iteration, which may overlap
    // where it moves to. The slots' updates after the last iteration changed
    // no address in addresses_
    uint64_t const bytes = graphcode_.node_type(value_id).size_bytes();
    std::memmove(loop_start, addresses_[extra_id], bytes);
    top_ = loop_start;
    addresses_[value_id] = allocate(bytes);
    id = value_id;
    return GraphEvalError::Success;
}

Result<GraphOutputs> Lite::run()
{
    if (graphcode_.validation_result() != GraphEvalError::Success) {
        return graphcode_.validation_result();
    }

    BOOST_OUTCOME_TRY(load_inputs());

    // The table holds the previous run's addresses. Every op's node starts
    // with none, so that run_ops gives memory to each node that needs it the
    // first time it runs
    std::fill(
        addresses_ + graphcode_.n_inputs(),
        addresses_ + graphcode_.n_nodes(),
        nullptr);

    uint8_t const *code = graphcode_.ops();
    // Not const: Result converts only from a non-const GraphEvalError
    auto result = run_ops(code, graphcode_.n_inputs(), graphcode_.n_ops());
    if (MONAD_UNLIKELY(result != GraphEvalError::Success)) {
        return result;
    }

    auto const &output_ids = graphcode_.output_ids();
    GraphOutputs outputs;
    outputs.count = output_ids.size();
    for (size_t i = 0; i < output_ids.size(); i++) {
        outputs.tensors[i] = node(output_ids[i]);
    }
    return outputs;
}

MONAD_GRAPH_EVAL_NAMESPACE_END
