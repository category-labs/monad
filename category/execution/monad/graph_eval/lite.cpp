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
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/unaligned.hpp>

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
AxisSplit split_at(Shape const &shape, size_t const axis)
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
    size_t const size = dtype_size(x.type().dtype());
    AxisSplit const xs = split_at(x.type().shape(), axis);
    uint64_t const slice = xs.inner * size;
    uint64_t const count = indices.type().shape().size();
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
                    std::memcpy(
                        out.data() + (o * count + k) * slice,
                        x.data() + (o * xs.length + i) * slice,
                        slice);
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

template <Opcode Op>
GraphEvalError eval_op(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id);

template <>
GraphEvalError eval_op<Opcode::Literal>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *,
    node_id_t output_id)
{
    skip<OpParams<Opcode::Literal>>(code);
    auto const &tensor_type = graphcode.node_type(output_id);
    skip_bytes(code, tensor_type.size_bytes());
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::TensorRef>(
    State &state, Graphcode const &graphcode, uint8_t const *&code,
    uint8_t *arena, node_id_t output_id)
{
    skip<TensorType>(code);
    auto const address = take<Address>(code);
    auto const offset = take<uint32_t>(code);
    CodeRef const ref{address, offset};
    Tensor out{
        graphcode.node_type(output_id),
        graphcode.node_address_in_arena(output_id, arena)};
    return load_code_tensor(state, ref, out);
}

template <>
GraphEvalError eval_op<Opcode::Reshape>(
    State &, Graphcode const &, uint8_t const *&code, uint8_t *, node_id_t)
{
    skip<Shape>(code);
    skip<node_id_t>(code);
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::Transpose>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis0 = take<uint8_t>(code);
    auto const axis1 = take<uint8_t>(code);
    auto const input_id = take<node_id_t>(code);
    transpose(
        graphcode.node_type(input_id),
        graphcode.node_address(input_id, arena),
        axis0,
        axis1,
        graphcode.node_address_in_arena(output_id, arena));
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::Concat>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    size_t const n_inputs = take<uint8_t>(code);
    std::array<TensorType const *, MAX_CONCAT_INPUTS> input_types;
    std::array<uint8_t const *, MAX_CONCAT_INPUTS> inputs;
    for (size_t i = 0; i < n_inputs; i++) {
        auto const input_id = take<node_id_t>(code);
        input_types[i] = &graphcode.node_type(input_id);
        inputs[i] = graphcode.node_address(input_id, arena);
    }
    concat(
        n_inputs,
        input_types,
        inputs,
        axis,
        graphcode.node_type(output_id),
        graphcode.node_address_in_arena(output_id, arena));
    return GraphEvalError::Success;
}

[[gnu::always_inline]]
inline Tensor take_input_tensor(
    Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena)
{
    auto const id = take<node_id_t>(code);
    return Tensor{
        graphcode.node_type(id),
        const_cast<uint8_t *>(graphcode.node_address(id, arena))};
}

[[gnu::always_inline]]
inline Tensor
output_tensor(Graphcode const &graphcode, node_id_t id, uint8_t *arena)
{
    return Tensor{
        graphcode.node_type(id), graphcode.node_address_in_arena(id, arena)};
}

template <>
GraphEvalError eval_op<Opcode::QMatMul>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const bits = take<uint8_t>(code);
    skip<Dtype>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto const y = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
    qmatmul(x, y, bits, out);
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::CumSum>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
    cumsum(x, axis, out);
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ArgMin>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
    arg_extreme(x, axis, out, [](auto const a, auto const b) { return a < b; });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ArgMax>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
    arg_extreme(x, axis, out, [](auto const a, auto const b) { return a > b; });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::ReduceSum>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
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
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
    reduce(x, axis, out, [](auto const a, auto const b) {
        return std::max(a, b);
    });
    return GraphEvalError::Success;
}

template <>
GraphEvalError eval_op<Opcode::Gather>(
    State &, Graphcode const &graphcode, uint8_t const *&code, uint8_t *arena,
    node_id_t output_id)
{
    auto const axis = take<uint8_t>(code);
    auto const x = take_input_tensor(graphcode, code, arena);
    auto const indices = take_input_tensor(graphcode, code, arena);
    auto out = output_tensor(graphcode, output_id, arena);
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
    // TODO: get rid of the const_cast, if we can
    return Tensor{
        graphcode_.node_type(id),
        const_cast<uint8_t *>(graphcode_.node_address(id, arena_))};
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
    ScalarRegisterFile &registers)
    : graphcode_(graphcode)
    , state_(state)
    , inputs_(inputs)
    , arena_(arena)
    , registers_(registers)
{
}

Result<GraphOutputs> Lite::run()
{
    if (graphcode_.validation_result() != GraphEvalError::Success) {
        return graphcode_.validation_result();
    }

    BOOST_OUTCOME_TRY(load_inputs());

    uint8_t const *code = graphcode_.ops();
    for (size_t i = 0; i < graphcode_.n_ops(); i++) {
        auto const output_tensor =
            static_cast<node_id_t>(graphcode_.n_inputs() + i);
        auto const opcode = take<Opcode>(code);
        auto result = visit_op(opcode, [&]<Opcode Op>() -> GraphEvalError {
            // Only Scalar nodes use the register file
            if constexpr (Op == Opcode::Scalar) {
                return eval_scalar(
                    graphcode_, code, arena_, registers_, output_tensor);
            }
            else {
                return eval_op<Op>(
                    state_, graphcode_, code, arena_, output_tensor);
            }
        });
        if (MONAD_UNLIKELY(result != GraphEvalError::Success)) {
            return result;
        }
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
