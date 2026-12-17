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

#include "category/core/assert.h"
#include "category/execution/monad/graph_eval/graph.hpp"
#include "category/execution/monad/graph_eval/graph_eval_error.hpp"
#include <category/core/result.hpp>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>

#include <cstddef>
#include <cstdint>
#include <span>
#include <tuple>
#include <type_traits>
#include <variant>
#include <vector>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

enum class GraphcodeVersion : uint8_t
{
    // As in EIP-3540, the first version is 1
    V1 = 1,
    Invalid
};

using node_id_t = uint16_t;
using register_id_t = uint8_t;

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, GraphcodeVersion &out)
{
    std::underlying_type_t<GraphcodeVersion> id;
    MONAD_GRAPH_EVAL_TRY(read_next(input, id));
    if (id >= static_cast<std::underlying_type_t<GraphcodeVersion>>(
                  GraphcodeVersion::Invalid)) {
        return GraphEvalError::GraphValidationError;
    }
    out = static_cast<GraphcodeVersion>(id);
    return GraphEvalError::Success;
}

template <typename P, size_t N>
struct OpInfoImpl
{
    using Params = P;
    static constexpr size_t ARITY = N;
};

template <typename P, size_t N>
struct ScalarFnInfoImpl
{
    using Params = P;
    static constexpr size_t ARITY = N;
};

// The opcodes, as the graph eval MIP numbers them, each given explicitly since
// the bytecode stores them
enum class Opcode : uint8_t
{
    // Elementwise scalar operation.
    // Scalar(Shape outputShape, uint16_t[] inputs)
    Scalar = 0,

    Literal = 1,
    TensorRef = 2,

    Reshape = 3,
    Transpose = 4,
    Concat = 5,

    QMatMul = 6,

    CumSum = 7,

    ArgMin = 8,
    ArgMax = 9,

    ReduceSum = 10,
    ReduceMax = 11,

    Gather = 12,

    // Runs a body of ops n times, each iteration's carried outputs becoming
    // the next one's carried inputs; validate_op<Loop> describes it
    Loop = 13,

    Invalid
};

// One more than the largest opcode, so the size of a table indexed by opcode
constexpr size_t N_OPS = static_cast<size_t>(Opcode::Invalid);

template <Opcode>
struct OpInfo;

template <Opcode Op>
using OpParams = OpInfo<Op>::Params;

template <Opcode Op>
constexpr size_t OpArity = OpInfo<Op>::ARITY;

template <>
struct OpInfo<Opcode::Scalar> : OpInfoImpl<Shape, 0>
{
};

template <>
struct OpInfo<Opcode::Literal> : OpInfoImpl<TensorType, 0>
{
};

template <>
struct OpInfo<Opcode::TensorRef>
    : OpInfoImpl<std::tuple<TensorType, Address, uint32_t>, 0>
{
};

template <>
struct OpInfo<Opcode::Reshape> : OpInfoImpl<Shape, 1>
{
};

template <>
struct OpInfo<Opcode::Transpose> : OpInfoImpl<std::tuple<uint8_t, uint8_t>, 1>
{
};

// Params axis and n_inputs. Its n_inputs input ids follow them, read by its
// validator and each engine, as Scalar's are, so its arity here is 0
template <>
struct OpInfo<Opcode::Concat> : OpInfoImpl<std::tuple<uint8_t, uint8_t>, 0>
{
};

template <>
struct OpInfo<Opcode::QMatMul> : OpInfoImpl<std::tuple<uint8_t, Dtype>, 2>
{
};

template <>
struct OpInfo<Opcode::CumSum> : OpInfoImpl<uint8_t, 1>
{
};

template <>
struct OpInfo<Opcode::ArgMin> : OpInfoImpl<uint8_t, 1>
{
};

template <>
struct OpInfo<Opcode::ArgMax> : OpInfoImpl<uint8_t, 1>
{
};

template <>
struct OpInfo<Opcode::ReduceSum> : OpInfoImpl<uint8_t, 1>
{
};

template <>
struct OpInfo<Opcode::ReduceMax> : OpInfoImpl<uint8_t, 1>
{
};

template <>
struct OpInfo<Opcode::Gather> : OpInfoImpl<uint8_t, 2>
{
};

// Params n and n_inputs. Its input ids, its return list and its body follow
// them, read by its validator and by Lite, so its arity here is 0
template <>
struct OpInfo<Opcode::Loop> : OpInfoImpl<std::tuple<uint16_t, uint8_t>, 0>
{
};

// Whether op Op's node gets arena memory of its own when it runs: a Literal's
// data stays in the code, a Reshape is a view of its input's data, and a Loop
// places its value itself
template <Opcode Op>
constexpr bool op_allocates =
    Op != Opcode::Literal && Op != Opcode::Reshape && Op != Opcode::Loop;

// The arena memory a tensor of `bytes` bytes takes: rounded up to
// TENSOR_DATA_ALIGNMENT, so that the next tensor starts at a multiple of it
constexpr uint64_t arena_bytes(uint64_t const bytes)
{
    return (bytes + TENSOR_DATA_ALIGNMENT - 1) & ~(TENSOR_DATA_ALIGNMENT - 1);
}

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, Opcode &out)
{
    std::underlying_type_t<Opcode> id;
    MONAD_GRAPH_EVAL_TRY(read_next(input, id));
    // A valid id is one of the enumerators below Invalid, each listed here
    auto const op = static_cast<Opcode>(id);
    switch (op) {
    case Opcode::Scalar:
    case Opcode::Literal:
    case Opcode::TensorRef:
    case Opcode::Reshape:
    case Opcode::Transpose:
    case Opcode::Concat:
    case Opcode::QMatMul:
    case Opcode::CumSum:
    case Opcode::ArgMin:
    case Opcode::ArgMax:
    case Opcode::ReduceSum:
    case Opcode::ReduceMax:
    case Opcode::Gather:
    case Opcode::Loop:
        out = op;
        return GraphEvalError::Success;
    case Opcode::Invalid:
        break;
    }
    return GraphEvalError::InvalidOp;
}

template <>
[[gnu::always_inline]] inline Opcode take<Opcode>(uint8_t const *&code)
{
    return static_cast<Opcode>(take<std::underlying_type_t<Opcode>>(code));
}

template <typename F>
[[gnu::always_inline]]
inline auto visit_op(Opcode const op, F &&f)
{
    switch (op) {
    case Opcode::Scalar:
        return f.template operator()<Opcode::Scalar>();
    case Opcode::Literal:
        return f.template operator()<Opcode::Literal>();
    case Opcode::TensorRef:
        return f.template operator()<Opcode::TensorRef>();
    case Opcode::Reshape:
        return f.template operator()<Opcode::Reshape>();
    case Opcode::Transpose:
        return f.template operator()<Opcode::Transpose>();
    case Opcode::Concat:
        return f.template operator()<Opcode::Concat>();
    case Opcode::QMatMul:
        return f.template operator()<Opcode::QMatMul>();
    case Opcode::CumSum:
        return f.template operator()<Opcode::CumSum>();
    case Opcode::ArgMin:
        return f.template operator()<Opcode::ArgMin>();
    case Opcode::ArgMax:
        return f.template operator()<Opcode::ArgMax>();
    case Opcode::ReduceSum:
        return f.template operator()<Opcode::ReduceSum>();
    case Opcode::ReduceMax:
        return f.template operator()<Opcode::ReduceMax>();
    case Opcode::Gather:
        return f.template operator()<Opcode::Gather>();
    case Opcode::Loop:
        return f.template operator()<Opcode::Loop>();
    case Opcode::Invalid:
        MONAD_ABORT();
    }
    MONAD_ABORT();
}

enum class ScalarFn : uint8_t
{
    Add,
    Sub,
    Mul,
    Divc, /* uint64_t divisor */
    Div,

    Lt,
    Le,
    Eq,

    Where,

    Min,
    Max,
    Saturate, /* Dtype dtype */
    // TODO: think about truncating conversion

    QMul, /* uint8_t frac_bits */
    QDiv, /* uint8_t frac_bits */
    QExp, /* uint8_t frac_bits */
    QInvSqrt, /* uint8_t frac_bits */

    ISqrt,

    // Bitwise
    BAnd,
    BOr,
    BXor,
    BNot,

    // Shifts
    Shr,
    Shl,

    Invalid
};

template <ScalarFn>
struct ScalarFnInfo;

template <ScalarFn Fn>
using FnParams = ScalarFnInfo<Fn>::Params;

template <ScalarFn Fn>
constexpr size_t FnArity = ScalarFnInfo<Fn>::ARITY;

template <>
struct ScalarFnInfo<ScalarFn::Add> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Sub> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Mul> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Divc> : ScalarFnInfoImpl<uint64_t, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Div> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Lt> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Le> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Eq> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Where> : ScalarFnInfoImpl<std::monostate, 3>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Min> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Max> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Saturate> : ScalarFnInfoImpl<Dtype, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::QMul> : ScalarFnInfoImpl<uint8_t, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::QDiv> : ScalarFnInfoImpl<uint8_t, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::QExp> : ScalarFnInfoImpl<uint8_t, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::QInvSqrt> : ScalarFnInfoImpl<uint8_t, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::ISqrt> : ScalarFnInfoImpl<std::monostate, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::BAnd> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::BOr> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::BXor> : ScalarFnInfoImpl<std::monostate, 2>
{
};

template <>
struct ScalarFnInfo<ScalarFn::BNot> : ScalarFnInfoImpl<std::monostate, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Shr> : ScalarFnInfoImpl<uint8_t, 1>
{
};

template <>
struct ScalarFnInfo<ScalarFn::Shl> : ScalarFnInfoImpl<uint8_t, 1>
{
};

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, ScalarFn &out)
{
    std::underlying_type_t<ScalarFn> id;
    MONAD_GRAPH_EVAL_TRY(read_next(input, id));
    if (id >=
        static_cast<std::underlying_type_t<ScalarFn>>(ScalarFn::Invalid)) {
        return GraphEvalError::InvalidOp;
    }
    out = static_cast<ScalarFn>(id);
    return GraphEvalError::Success;
}

template <>
[[gnu::always_inline]] inline ScalarFn take<ScalarFn>(uint8_t const *&code)
{
    return static_cast<ScalarFn>(take<std::underlying_type_t<ScalarFn>>(code));
}

template <typename F>
[[gnu::always_inline]]
inline auto visit_fn(ScalarFn const fn, F &&f)
{
    switch (fn) {
    case ScalarFn::Add:
        return f.template operator()<ScalarFn::Add>();
    case ScalarFn::Sub:
        return f.template operator()<ScalarFn::Sub>();
    case ScalarFn::Mul:
        return f.template operator()<ScalarFn::Mul>();
    case ScalarFn::Divc:
        return f.template operator()<ScalarFn::Divc>();
    case ScalarFn::Div:
        return f.template operator()<ScalarFn::Div>();
    case ScalarFn::Lt:
        return f.template operator()<ScalarFn::Lt>();
    case ScalarFn::Le:
        return f.template operator()<ScalarFn::Le>();
    case ScalarFn::Eq:
        return f.template operator()<ScalarFn::Eq>();
    case ScalarFn::Where:
        return f.template operator()<ScalarFn::Where>();
    case ScalarFn::Min:
        return f.template operator()<ScalarFn::Min>();
    case ScalarFn::Max:
        return f.template operator()<ScalarFn::Max>();
    case ScalarFn::Saturate:
        return f.template operator()<ScalarFn::Saturate>();
    case ScalarFn::QMul:
        return f.template operator()<ScalarFn::QMul>();
    case ScalarFn::QDiv:
        return f.template operator()<ScalarFn::QDiv>();
    case ScalarFn::QExp:
        return f.template operator()<ScalarFn::QExp>();
    case ScalarFn::QInvSqrt:
        return f.template operator()<ScalarFn::QInvSqrt>();
    case ScalarFn::ISqrt:
        return f.template operator()<ScalarFn::ISqrt>();
    case ScalarFn::BAnd:
        return f.template operator()<ScalarFn::BAnd>();
    case ScalarFn::BOr:
        return f.template operator()<ScalarFn::BOr>();
    case ScalarFn::BXor:
        return f.template operator()<ScalarFn::BXor>();
    case ScalarFn::BNot:
        return f.template operator()<ScalarFn::BNot>();
    case ScalarFn::Shr:
        return f.template operator()<ScalarFn::Shr>();
    case ScalarFn::Shl:
        return f.template operator()<ScalarFn::Shl>();
    case ScalarFn::Invalid:
        MONAD_ABORT();
    }
    MONAD_ABORT();
}

// What a LOOP's carried slot gets for its next iteration, which the validator
// works out once from the LOOP's return list, following Reshapes back to the
// node whose data they view
enum class LoopSlotKind : uint8_t
{
    // Data a body op computes: the slot's node, which gets a region of the
    // slot's size each iteration, one no carried input points into
    Op,
    // Whatever carried input `from` points to: that input returned as it is,
    // or a Reshape of it
    Pass,
    // Data never in a region: the slot's node, an outer node, a Literal or
    // a Reshape of one, whose address is the same every iteration
    Fixed,
};

// One of a LOOP's carried slots, in Graphcode::loop_slots in the order of the
// LOOPs, then of their slots. A LOOP's regions take 2C bytes of the arena, for
// carried slots of C bytes in all, each rounded: regions 2j and 2j + 1 have
// slot j's rounded size, and are shared by every slot of that size
struct LoopSlot
{
    // The regions of this slot's rounded size, a bit each
    uint32_t fits;
    // Op: the body node computed into a region; Fixed: the node the slot
    // gets
    node_id_t node;
    LoopSlotKind kind;
    // Pass: the carried input it gets; Op: the first slot fed by the same
    // node, whose region every slot `node` feeds shares
    uint8_t from;
};

static_assert(sizeof(LoopSlot) == 8);
static_assert(2 * MAX_LOOP_INPUTS <= 32);

// A validated graph. Its nodes are numbered in the order of the code: the
// inputs, then each top-level op. A LOOP at id k numbers its own: its index
// tensor is k, its carried inputs k + 1 to k + n_inputs, its body ops follow,
// and its value takes the id after its last body op. A LOOP's body nodes
// can't be read once it has finished, and their memory is reused
//
// Where each node's data is isn't recorded here: each engine works it out as
// it runs, in a table of addresses for the call
class Graphcode
{
    friend class GraphcodeValidator;
    friend class Interpreter;
    friend class FastInterpreter;

    Graphcode() = default;

    uint8_t const *ops_{nullptr};
    // Top-level ops only: each LOOP's body ops are counted in its own code
    size_t n_ops_{0};

    std::vector<TensorType> tensor_types_;
    std::vector<LoopSlot> loop_slots_;
    size_t n_inputs_{0};
    std::vector<node_id_t> output_ids_;

    GraphEvalError validation_result_{GraphEvalError::InternalError};

public:
    constexpr GraphEvalError validation_result() const
    {
        return validation_result_;
    }

    constexpr uint8_t const *ops() const
    {
        return ops_;
    }

    constexpr size_t n_ops() const
    {
        return n_ops_;
    }

    constexpr size_t n_inputs() const
    {
        return n_inputs_;
    }

    constexpr std::vector<node_id_t> const &output_ids() const
    {
        return output_ids_;
    }

    // Every node with an id, LOOPs' body nodes included: the size a call's
    // table of node addresses needs
    constexpr size_t n_nodes() const
    {
        return tensor_types_.size();
    }

    constexpr TensorType const &node_type(size_t node_id) const
    {
        return tensor_types_[node_id];
    }

    // Every LOOP's carried slots, as LoopSlot describes
    constexpr LoopSlot const *loop_slots() const
    {
        return loop_slots_.data();
    }

    // Approximate in-memory footprint in bytes, which the VM's code cache
    // counts in an entry's weight, as storage_page_t::byte_size is for the
    // storage cache: this object and its tables' capacity. The tables take 28
    // bytes for each node and 8 for each of a LOOP's carried slots, many times
    // the code's own size
    constexpr size_t byte_size() const noexcept
    {
        return sizeof(Graphcode) +
               tensor_types_.capacity() * sizeof(TensorType) +
               loop_slots_.capacity() * sizeof(LoopSlot) +
               output_ids_.capacity() * sizeof(node_id_t);
    }
};

Graphcode validate(std::span<uint8_t const>);

MONAD_GRAPH_EVAL_NAMESPACE_END
