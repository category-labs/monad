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

#include "category/core/assert.h"
#include "category/execution/monad/graph_eval/config.hpp"
#include "category/execution/monad/graph_eval/constants.hpp"
#include "category/execution/monad/graph_eval/graph_eval_error.hpp"
#include "category/execution/monad/graph_eval/tensor.hpp"
#include "category/execution/monad/graph_eval/types.hpp"
#include <category/execution/monad/graph_eval/graphcode.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <limits>
#include <utility>
#include <vector>

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_BEGIN

// Validation reads the code with graph.hpp's read_next, and every function
// returns a GraphEvalError, Success or the error that makes the graph invalid,
// and writes its result to a reference. A Result<T> for each read cost most of
// validate's time (FINDINGS.md)

[[gnu::always_inline]]
inline GraphEvalError binop_fn(std::array<Dtype, 2> const &args, Dtype &out)
{
    auto const &[x, y] = args;
    if (x != y) {
        return GraphEvalError::TypeError;
    }
    out = x;
    return GraphEvalError::Success;
}

[[gnu::always_inline]]
inline GraphEvalError cmp_fn(std::array<Dtype, 2> const &args, Dtype &out)
{
    auto const &[x, y] = args;
    if (x != y) {
        return GraphEvalError::TypeError;
    }
    out = Dtype::uint8;
    return GraphEvalError::Success;
}

[[gnu::always_inline]]
inline GraphEvalError
qbinop_fn(uint8_t const frac_bits, std::array<Dtype, 2> const &args, Dtype &out)
{
    auto const &[x, y] = args;
    if (x != y) {
        return GraphEvalError::TypeError;
    }
    if (frac_bits > 8 * dtype_size(x)) {
        return GraphEvalError::GraphValidationError;
    }
    out = x;
    return GraphEvalError::Success;
}

[[gnu::always_inline]]
inline GraphEvalError
qunop_fn(uint8_t const frac_bits, std::array<Dtype, 1> const &args, Dtype &out)
{
    auto const &[x] = args;
    if (frac_bits > 8 * dtype_size(x)) {
        return GraphEvalError::GraphValidationError;
    }
    out = x;
    return GraphEvalError::Success;
}

MONAD_GRAPH_EVAL_ANONYMOUS_NAMESPACE_END

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

class ScalarValidator
{
    // The GraphcodeValidator's code, read in place
    std::span<uint8_t const> &code_;
    size_t n_inputs_;
    size_t n_constants_;
    std::array<Dtype, MAX_SCALAR_REGISTERS> register_dtypes_;
    std::array<bool, MAX_SCALAR_REGISTERS> register_initialized_{false};
    // A bitmap of the current function's output operands, to check that the
    // output doesn't clash.
    uint32_t fn_operands_ = 0;
    static_assert(MAX_SCALAR_REGISTERS <= 32);

    // Checks fn Fn's operand dtypes, and writes its result's dtype to `out`
    template <ScalarFn Fn>
    GraphEvalError validate_fn(
        FnParams<Fn> const &, std::array<Dtype, FnArity<Fn>> const &,
        Dtype &out);

    GraphEvalError read_fn_arg(Dtype &out)
    {
        register_id_t id;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, id));
        if (id >= MAX_SCALAR_REGISTERS) {
            return GraphEvalError::GraphValidationError;
        }
        if (!register_initialized_[id]) {
            // Register was read before ever being written to.
            return GraphEvalError::GraphValidationError;
        }
        fn_operands_ |= uint32_t{1} << id;
        out = register_dtypes_[id];
        return GraphEvalError::Success;
    }

    template <size_t N>
    [[gnu::always_inline]]
    GraphEvalError read_fn_args(std::array<Dtype, N> &args)
    {
        for (size_t i = 0; i < N; i++) {
            MONAD_GRAPH_EVAL_TRY(read_fn_arg(args[i]));
        }
        return GraphEvalError::Success;
    }

    // Index of the first general-purpose register.
    size_t first_gp_reg()
    {
        return n_inputs_ + n_constants_;
    }

    [[gnu::always_inline]]
    GraphEvalError read_output_register(size_t &out)
    {
        register_id_t reg;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, reg));
        if (reg < first_gp_reg() || reg >= MAX_SCALAR_REGISTERS) {
            return GraphEvalError::GraphValidationError;
        }
        if ((fn_operands_ >> reg) & 1) {
            return GraphEvalError::GraphValidationError;
        }
        out = reg;
        return GraphEvalError::Success;
    }

    void set_register(size_t const i, Dtype const dtype)
    {
        register_dtypes_[i] = dtype;
        register_initialized_[i] = true;
    }

public:
    ScalarValidator(
        std::span<uint8_t const> &code, size_t const n_inputs,
        std::array<Dtype, MAX_SCALAR_INPUTS> const &input_types)
        : code_(code)
        , n_inputs_(n_inputs)
    {
        MONAD_DEBUG_ASSERT(n_inputs <= MAX_SCALAR_INPUTS);
        for (size_t i = 0; i < n_inputs; i++) {
            set_register(i, input_types[i]);
        }
    }

    // Reads the constants and fns after a Scalar node's inputs, and writes
    // the dtype of the last fn's result, the node's, to `out`
    GraphEvalError validate(Dtype &out);
};

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Add>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Add>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Sub>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Sub>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Mul>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Mul>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Divc>(
    uint64_t const &denominator,
    std::array<Dtype, FnArity<ScalarFn::Divc>> const &args, Dtype &out)
{
    if (denominator == 0) {
        return GraphEvalError::DivisionByZero;
    }
    out = args[0];
    return GraphEvalError::Success;
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Div>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Div>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Lt>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Lt>> const &args, Dtype &out)
{
    return cmp_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Le>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Le>> const &args, Dtype &out)
{
    return cmp_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Eq>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Eq>> const &args, Dtype &out)
{
    return cmp_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Where>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Where>> const &args, Dtype &out)
{
    auto const &[cond, x, y] = args;
    if (cond != Dtype::uint8 || x != y) {
        return GraphEvalError::TypeError;
    }
    out = x;
    return GraphEvalError::Success;
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Min>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Min>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Max>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::Max>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Saturate>(
    Dtype const &result_dtype,
    std::array<Dtype, FnArity<ScalarFn::Saturate>> const &, Dtype &out)
{
    out = result_dtype;
    return GraphEvalError::Success;
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::QMul>(
    uint8_t const &frac_bits,
    std::array<Dtype, FnArity<ScalarFn::QMul>> const &args, Dtype &out)
{
    return qbinop_fn(frac_bits, args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::QDiv>(
    uint8_t const &frac_bits,
    std::array<Dtype, FnArity<ScalarFn::QDiv>> const &args, Dtype &out)
{
    return qbinop_fn(frac_bits, args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::QExp>(
    uint8_t const &frac_bits,
    std::array<Dtype, FnArity<ScalarFn::QExp>> const &args, Dtype &out)
{
    return qunop_fn(frac_bits, args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::QInvSqrt>(
    uint8_t const &frac_bits,
    std::array<Dtype, FnArity<ScalarFn::QInvSqrt>> const &args, Dtype &out)
{
    return qunop_fn(frac_bits, args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::ISqrt>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::ISqrt>> const &args, Dtype &out)
{
    auto const &[x] = args;
    out = x;
    return GraphEvalError::Success;
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::BAnd>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::BAnd>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::BOr>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::BOr>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::BXor>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::BXor>> const &args, Dtype &out)
{
    return binop_fn(args, out);
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::BNot>(
    std::monostate const &,
    std::array<Dtype, FnArity<ScalarFn::BNot>> const &args, Dtype &out)
{
    out = args[0];
    return GraphEvalError::Success;
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Shr>(
    uint8_t const &shift, std::array<Dtype, FnArity<ScalarFn::Shr>> const &args,
    Dtype &out)
{
    if (shift > 8 * dtype_size(args[0])) {
        return GraphEvalError::GraphValidationError;
    }
    out = args[0];
    return GraphEvalError::Success;
}

template <>
GraphEvalError ScalarValidator::validate_fn<ScalarFn::Shl>(
    uint8_t const &shift, std::array<Dtype, FnArity<ScalarFn::Shl>> const &args,
    Dtype &out)
{
    if (shift > 8 * dtype_size(args[0])) {
        return GraphEvalError::GraphValidationError;
    }
    out = args[0];
    return GraphEvalError::Success;
}

GraphEvalError ScalarValidator::validate(Dtype &out)
{
    uint8_t n_constants;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_constants));
    n_constants_ = n_constants;
    if (n_constants_ + n_inputs_ > MAX_SCALAR_REGISTERS) {
        return GraphEvalError::GraphValidationError;
    }
    for (size_t i = 0; i < n_constants_; i++) {
        Dtype dtype;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, dtype));
        set_register(n_inputs_ + i, dtype);
        MONAD_GRAPH_EVAL_TRY(skip_next(code_, dtype_size(dtype)));
    }

    uint8_t n_fns;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_fns));
    if (n_fns == 0 || n_fns > MAX_SCALAR_FNS) {
        return GraphEvalError::GraphValidationError;
    }

    for (size_t i = 0; i < n_fns; i++) {
        ScalarFn fn;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, fn));
        fn_operands_ = 0;
        Dtype fn_result_dtype;
        GraphEvalError const error =
            visit_fn(fn, [&]<ScalarFn Fn>() -> GraphEvalError {
                FnParams<Fn> params;
                MONAD_GRAPH_EVAL_TRY(read_next(code_, params));
                std::array<Dtype, FnArity<Fn>> args;
                MONAD_GRAPH_EVAL_TRY(read_fn_args(args));
                return validate_fn<Fn>(params, args, fn_result_dtype);
            });
        if (MONAD_UNLIKELY(error != GraphEvalError::Success)) {
            return error;
        }

        // Read the destination register. The last fn has no
        // destination register, and its output will be written
        // directly to the result tensor.
        if (i + 1 < n_fns) {
            size_t output_register;
            MONAD_GRAPH_EVAL_TRY(read_output_register(output_register));
            set_register(output_register, fn_result_dtype);
        }
        else {
            out = fn_result_dtype;
        }
    }
    return GraphEvalError::Success;
}

class GraphcodeValidator
{
    // A node of the LOOP body being validated: the node whose data it is,
    // itself or, for a Reshape, its input's, and whether that's a node that
    // gets arena memory of its own
    struct BodyNode
    {
        uint32_t root;
        bool allocates;
    };

    std::span<uint8_t const> code_;
    // The arena memory the nodes that can still be read take, each rounded
    // up to TENSOR_DATA_ALIGNMENT: always a multiple of it, as is ARENA_SIZE
    size_t memory_usage_ = 0;
    // The top-level ops and every LOOP body's ops validated so far, which
    // MAX_GRAPH_OPS bounds together
    size_t total_ops_ = 0;
    // Set by validate_op<Reshape>: its input, whose data it views
    node_id_t view_input_ = 0;
    // One byte per node, set for each finished LOOP's body nodes, which can't
    // be read. A node past its end can be: it stays empty for a graph without
    // a LOOP
    std::vector<uint8_t> unreadable_;
    // The LOOP body being validated: its first op's id, its nodes from there,
    // and the arena memory of those that get memory of their own
    size_t first_body_ = 0;
    std::vector<BodyNode> body_nodes_;
    uint64_t body_bytes_ = 0;
    Graphcode graphcode_;

    explicit GraphcodeValidator(std::span<uint8_t const> const code)
        : code_(code)
    {
    }

    // Arena memory for a tensor of `type`, rounded up to
    // TENSOR_DATA_ALIGNMENT. memory_usage_ and ARENA_SIZE are multiples of
    // it, so the rounded size fits if the size does
    GraphEvalError allocate(TensorType const &type)
    {
        if (ARENA_SIZE - memory_usage_ < type.size_bytes()) {
            return GraphEvalError::OutOfMemory;
        }
        memory_usage_ += arena_bytes(type.size_bytes());
        return GraphEvalError::Success;
    }

    bool readable(size_t const node_id) const
    {
        return node_id >= unreadable_.size() || !unreadable_[node_id];
    }

    // An input of the node being validated. That node's type is already the
    // last entry in tensor_types_, written in place, and its inputs must be
    // earlier nodes that can still be read
    [[gnu::always_inline]]
    GraphEvalError read_op_input(TensorType const *&out)
    {
        node_id_t input_id;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, input_id));
        if (input_id >= graphcode_.tensor_types_.size() - 1 ||
            !readable(input_id)) {
            return GraphEvalError::InvalidInput;
        }
        out = &graphcode_.tensor_types_[input_id];
        return GraphEvalError::Success;
    }

    template <Opcode Op>
    [[gnu::always_inline]]
    GraphEvalError
    read_op_inputs(std::array<TensorType const *, OpArity<Op>> &inputs)
    {
        for (size_t i = 0; i < OpArity<Op>; i++) {
            MONAD_GRAPH_EVAL_TRY(read_op_input(inputs[i]));
        }
        return GraphEvalError::Success;
    }

    // Validates `n_ops` ops, at the top level or in a LOOP's body, appending
    // each node's type to tensor_types_ and counting its arena memory
    template <bool InBody>
    GraphEvalError validate_ops(size_t n_ops);

    // Reads op Op's parameters and inputs, checks them, and writes its
    // result's type to `out`, its node's entry in tensor_types_
    template <Opcode Op>
    GraphEvalError validate_op(TensorType &out);

    // ReduceSum's and ReduceMax's: the axis, then the input
    GraphEvalError validate_dim_reduce(TensorType &out)
    {
        uint8_t dim;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, dim));
        TensorType const *x;
        MONAD_GRAPH_EVAL_TRY(read_op_input(x));
        if (dim >= x->shape().rank()) {
            return GraphEvalError::RankError;
        }
        if (x->shape().dimensions()[dim] == 0) {
            return GraphEvalError::ShapeError;
        }
        auto dimensions = x->shape().dimensions();
        dimensions[dim] = 1;
        Shape shape;
        MONAD_GRAPH_EVAL_TRY(Shape::make(x->shape().rank(), dimensions, shape));
        out = TensorType(x->dtype(), shape);
        return GraphEvalError::Success;
    }

    // ArgMin's and ArgMax's checks and shape are ReduceMax's, with Uint16
    // elements whatever the input's dtype: each is an index along axis,
    // below the input's dimension there, which is at most 65535
    GraphEvalError validate_arg_reduce(TensorType &out)
    {
        MONAD_GRAPH_EVAL_TRY(validate_dim_reduce(out));
        out = TensorType(Dtype::uint16, out.shape());
        return GraphEvalError::Success;
    }

    GraphEvalError validate();

public:
    static Graphcode validate(std::span<uint8_t const> const code)
    {
        GraphcodeValidator validator{code};
        GraphEvalError const error = validator.validate();
        if (error == GraphEvalError::Success) {
            Graphcode &graphcode = validator.graphcode_;
            // A LOOP's body nodes aren't in the room validate() reserves, so
            // the tables may have grown past what they hold, and byte_size
            // counts their capacity. Without a LOOP, tensor_types_ is full
            // and stays where it is
            graphcode.tensor_types_.shrink_to_fit();
            graphcode.loop_slots_.shrink_to_fit();
            graphcode.validation_result_ = GraphEvalError::Success;
            return std::move(graphcode);
        }

        // An invalid graph is never evaluated, only asked for its validation
        // result, so it keeps none of the tables built before the failure
        Graphcode invalid;
        invalid.validation_result_ = error;
        return invalid;
    }
};

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::Scalar>(TensorType &out)
{
    Shape output_shape;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, output_shape));
    uint8_t n_inputs;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_inputs));
    if (n_inputs > MAX_SCALAR_INPUTS) {
        return GraphEvalError::ArityError;
    }
    std::array<Dtype, MAX_SCALAR_INPUTS> input_dtypes;
    for (size_t i = 0; i < n_inputs; i++) {
        TensorType const *tensor_type;
        MONAD_GRAPH_EVAL_TRY(read_op_input(tensor_type));
        if (!tensor_type->shape().broadcasts_to(output_shape)) {
            return GraphEvalError::ShapeError;
        }
        input_dtypes[i] = tensor_type->dtype();
    }
    ScalarValidator validator{code_, n_inputs, input_dtypes};
    Dtype dtype;
    MONAD_GRAPH_EVAL_TRY(validator.validate(dtype));
    out = TensorType(dtype, output_shape);
    return GraphEvalError::Success;
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::Literal>(TensorType &out)
{
    MONAD_GRAPH_EVAL_TRY(read_next(code_, out));
    if (code_.size() < out.size_bytes()) {
        return GraphEvalError::GraphValidationError;
    }
    // The data stays in the code, unaligned, where the engines read it
    code_ = code_.subspan(out.size_bytes());
    return GraphEvalError::Success;
}

template <>
GraphEvalError
GraphcodeValidator::validate_op<Opcode::TensorRef>(TensorType &out)
{
    // The type, then the account's address and the elements' offset in its
    // code, which evaluation checks
    MONAD_GRAPH_EVAL_TRY(read_next(code_, out));
    Address address;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, address));
    uint32_t offset;
    return read_next(code_, offset);
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::Reshape>(TensorType &out)
{
    Shape shape;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, shape));
    TensorType const *input;
    MONAD_GRAPH_EVAL_TRY(read_op_input(input));
    if (input->shape().size() != shape.size()) {
        return GraphEvalError::ShapeError;
    }
    // A view of its input's data
    view_input_ =
        static_cast<node_id_t>(input - graphcode_.tensor_types_.data());
    out = TensorType(input->dtype(), shape);
    return GraphEvalError::Success;
}

template <>
GraphEvalError
GraphcodeValidator::validate_op<Opcode::Transpose>(TensorType &out)
{
    uint8_t axis0;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, axis0));
    uint8_t axis1;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, axis1));
    TensorType const *x;
    MONAD_GRAPH_EVAL_TRY(read_op_input(x));
    // A rank-0 x has no axis, so it fails here
    if (axis0 >= x->shape().rank() || axis1 >= x->shape().rank()) {
        return GraphEvalError::RankError;
    }
    std::array<uint16_t, MAX_RANK> dimensions = x->shape().dimensions();
    std::swap(dimensions[axis0], dimensions[axis1]);
    Shape shape;
    MONAD_GRAPH_EVAL_TRY(Shape::make(x->shape().rank(), dimensions, shape));
    out = TensorType(x->dtype(), shape);
    return GraphEvalError::Success;
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::Concat>(TensorType &out)
{
    uint8_t axis;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, axis));
    uint8_t n_inputs;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_inputs));
    if (n_inputs < 2 || n_inputs > MAX_CONCAT_INPUTS) {
        return GraphEvalError::ArityError;
    }
    // Each input after the first, x, must have x's dtype, rank and dimensions,
    // except along axis
    TensorType const *x;
    MONAD_GRAPH_EVAL_TRY(read_op_input(x));
    // A rank-0 x has no axis, so it fails here
    if (axis >= x->shape().rank()) {
        return GraphEvalError::RankError;
    }
    // At most MAX_CONCAT_INPUTS lengths of up to 65535 each, so no overflow
    uint32_t concat_len = x->shape().dimensions()[axis];
    for (size_t i = 1; i < n_inputs; i++) {
        TensorType const *y;
        MONAD_GRAPH_EVAL_TRY(read_op_input(y));
        if (x->dtype() != y->dtype()) {
            return GraphEvalError::TypeError;
        }
        if (x->shape().rank() != y->shape().rank()) {
            return GraphEvalError::RankError;
        }
        for (size_t d = 0; d < x->shape().rank(); d++) {
            if (d != axis &&
                x->shape().dimensions()[d] != y->shape().dimensions()[d]) {
                return GraphEvalError::ShapeError;
            }
        }
        concat_len += uint32_t{y->shape().dimensions()[axis]};
    }
    // The output's length along axis, which the MIP's MAX_DIM, 65535, bounds
    if (concat_len > std::numeric_limits<uint16_t>::max()) {
        return GraphEvalError::ShapeError;
    }

    std::array<uint16_t, MAX_RANK> dimensions = x->shape().dimensions();
    dimensions[axis] = static_cast<uint16_t>(concat_len);
    Shape shape;
    MONAD_GRAPH_EVAL_TRY(Shape::make(x->shape().rank(), dimensions, shape));
    out = TensorType(x->dtype(), shape);
    return GraphEvalError::Success;
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::QMatMul>(TensorType &out)
{
    uint8_t frac_bits;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, frac_bits));
    Dtype out_dtype;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, out_dtype));
    // Up to out_dtype's bit width
    if (frac_bits > 8 * dtype_size(out_dtype)) {
        return GraphEvalError::GraphValidationError;
    }
    std::array<TensorType const *, OpArity<Opcode::QMatMul>> inputs;
    MONAD_GRAPH_EVAL_TRY(read_op_inputs<Opcode::QMatMul>(inputs));
    auto const &[x, y] = inputs;
    if (x->shape().rank() != 2 || y->shape().rank() != 2) {
        return GraphEvalError::RankError;
    }
    // x is [m, k] and y is [n, k]; the output is [m, n]
    if (x->shape().dimensions()[1] != y->shape().dimensions()[1]) {
        return GraphEvalError::ShapeError;
    }
    if (x->dtype() != y->dtype()) {
        return GraphEvalError::TypeError;
    }
    // The kernels' menu (MIP_SPEC_CHANGES.md item 10): an output of the
    // inputs' signedness, either as wide as the inputs or wide: 32 bits for
    // 8-bit inputs, 64 for 16- and 32-bit ones (64-bit inputs: 64 only)
    size_t const in_width = dtype_size(x->dtype());
    size_t const out_width = dtype_size(out_dtype);
    if (dtype_signed(out_dtype) != dtype_signed(x->dtype()) ||
        (out_width != in_width && out_width != (in_width == 1 ? 4 : 8))) {
        return GraphEvalError::TypeError;
    }
    std::array<uint16_t, MAX_RANK> dimensions{};
    dimensions[0] = x->shape().dimensions()[0];
    dimensions[1] = y->shape().dimensions()[0];
    Shape shape;
    MONAD_GRAPH_EVAL_TRY(Shape::make(2, dimensions, shape));
    out = TensorType(out_dtype, shape);
    return GraphEvalError::Success;
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::CumSum>(TensorType &out)
{
    uint8_t dim;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, dim));
    TensorType const *x;
    MONAD_GRAPH_EVAL_TRY(read_op_input(x));
    if (dim >= x->shape().rank()) {
        return GraphEvalError::RankError;
    }
    out = *x;
    return GraphEvalError::Success;
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::ArgMin>(TensorType &out)
{
    return validate_arg_reduce(out);
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::ArgMax>(TensorType &out)
{
    return validate_arg_reduce(out);
}

template <>
GraphEvalError
GraphcodeValidator::validate_op<Opcode::ReduceSum>(TensorType &out)
{
    return validate_dim_reduce(out);
}

template <>
GraphEvalError
GraphcodeValidator::validate_op<Opcode::ReduceMax>(TensorType &out)
{
    return validate_dim_reduce(out);
}

template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::Gather>(TensorType &out)
{
    uint8_t dim;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, dim));
    std::array<TensorType const *, OpArity<Opcode::Gather>> inputs;
    MONAD_GRAPH_EVAL_TRY(read_op_inputs<Opcode::Gather>(inputs));
    auto const &[x, idx] = inputs;
    if (dim >= x->shape().rank()) {
        return GraphEvalError::RankError;
    }
    auto const output_rank =
        size_t{x->shape().rank()} - uint8_t{1} + idx->shape().rank();
    if (output_rank > MAX_RANK) {
        return GraphEvalError::RankError;
    }
    auto const rank = static_cast<uint8_t>(output_rank);
    std::array<uint16_t, MAX_RANK> dimensions{};
    for (size_t i = 0; i < dim; i++) {
        dimensions[i] = x->shape().dimensions()[i];
    }
    for (size_t j = 0; j < idx->shape().rank(); j++) {
        dimensions[dim + j] = idx->shape().dimensions()[j];
    }
    for (size_t i = dim + 1; i < x->shape().rank(); i++) {
        dimensions[idx->shape().rank() + i - 1] = x->shape().dimensions()[i];
    }
    Shape shape;
    MONAD_GRAPH_EVAL_TRY(Shape::make(rank, dimensions, shape));
    out = TensorType(x->dtype(), shape);
    return GraphEvalError::Success;
}

// A LOOP runs its body n times, n at least 1. Its params:
//
//     n: uint16
//     n_inputs: uint8                  // at most MAX_LOOP_INPUTS
//     inputs: [NodeId: n_inputs]
//     outputs: [NodeId: n_inputs + 1]  // carried outputs, then the extra one
//     n_ops: uint16                    // with every other op's, at most
//                                      // MAX_GRAPH_OPS
//     ops: [Op: n_ops]
//
// Its first id, k, is its index tensor: a uint16 of shape [], the iteration's
// number, from 0. Carried input j, at k + 1 + j, has input j's type: in
// iteration 0 it's input j, and in each later one the previous iteration's
// carried output j, which must have exactly its type. The body can read any
// earlier node that can still be read, outer ones included, but can't contain
// a LOOP. The return list may name any node that can be read at the end of
// the body, and is checked once the body is validated, except that a carried
// output mustn't be the index tensor or a Reshape of it, which the next
// iteration overwrites. The LOOP's value is the extra output's in the last
// iteration, at the id after the body's last op.
//
// While it runs, the LOOP takes, after the memory of the nodes before it, 64
// bytes for its index tensor, two regions for each carried slot (LoopSlot),
// and memory for each of the body's other nodes that gets memory of its own.
// Afterwards it takes only its value's.
//
// TODO (TODO.md, "Replace validate_op<Loop>'s second lookup of its type
// entry"): `out` is the index tensor's entry, which validate_ops appended at
// k. This writes it before appending anything, which may move the table, and
// neither this nor validate_ops uses it after that
template <>
GraphEvalError GraphcodeValidator::validate_op<Opcode::Loop>(TensorType &out)
{
    size_t const k = graphcode_.tensor_types_.size() - 1;
    out = TensorType(Dtype::uint16, Shape());

    uint16_t n;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n));
    if (n == 0) {
        return GraphEvalError::GraphValidationError;
    }
    uint8_t n_inputs;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_inputs));
    if (n_inputs > MAX_LOOP_INPUTS) {
        return GraphEvalError::ArityError;
    }
    // Copied, since appending the carried inputs may move the table
    std::array<TensorType, MAX_LOOP_INPUTS> types;
    for (size_t j = 0; j < n_inputs; j++) {
        TensorType const *input;
        MONAD_GRAPH_EVAL_TRY(read_op_input(input));
        types[j] = *input;
    }
    for (size_t j = 0; j < n_inputs; j++) {
        graphcode_.tensor_types_.push_back(types[j]);
    }
    std::array<node_id_t, MAX_LOOP_INPUTS + 1> output_ids;
    for (size_t j = 0; j <= n_inputs; j++) {
        MONAD_GRAPH_EVAL_TRY(read_next(code_, output_ids[j]));
    }
    uint16_t n_ops;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_ops));
    total_ops_ += n_ops;
    if (total_ops_ > MAX_GRAPH_OPS) {
        return GraphEvalError::GraphValidationError;
    }

    first_body_ = k + 1 + n_inputs;
    body_nodes_.clear();
    body_bytes_ = 0;
    MONAD_GRAPH_EVAL_TRY(validate_ops<true>(n_ops));

    // The id after the body's last op. Every id must fit in a node_id_t: the
    // code size limit keeps a deployed graph's within it, but nothing else
    // does (TODO.md, "Consider bounding a graph's nodes instead of its ops")
    size_t const value_id = graphcode_.tensor_types_.size();
    if (value_id > std::numeric_limits<node_id_t>::max()) {
        return GraphEvalError::GraphValidationError;
    }
    for (size_t j = 0; j <= n_inputs; j++) {
        if (output_ids[j] >= value_id || !readable(output_ids[j])) {
            return GraphEvalError::InvalidInput;
        }
    }

    // Each carried slot's rounded size, which two of the regions have
    std::array<uint64_t, MAX_LOOP_INPUTS> sizes;
    uint64_t regions_bytes = 0;
    for (size_t j = 0; j < n_inputs; j++) {
        sizes[j] = arena_bytes(types[j].size_bytes());
        regions_bytes += 2 * sizes[j];
    }
    size_t const first_slot = graphcode_.loop_slots_.size();
    for (size_t j = 0; j < n_inputs; j++) {
        node_id_t const id = output_ids[j];
        if (graphcode_.tensor_types_[id] != types[j]) {
            return GraphEvalError::TypeError;
        }
        LoopSlot slot{};
        // Data moves only between slots of the same byte size, so a size's
        // 2m regions are enough for its m slots: their inputs point into at
        // most m, and an iteration computes at most m more
        for (size_t a = 0; a < n_inputs; a++) {
            if (sizes[a] == sizes[j]) {
                slot.fits |= uint32_t{3} << (2 * a);
            }
        }
        size_t const root =
            id >= first_body_ ? body_nodes_[id - first_body_].root : id;
        if (root == k) {
            return GraphEvalError::GraphValidationError;
        }
        if (root > k && root < first_body_) {
            slot.kind = LoopSlotKind::Pass;
            slot.from = static_cast<uint8_t>(root - k - 1);
        }
        else if (
            root >= first_body_ && body_nodes_[root - first_body_].allocates) {
            slot.kind = LoopSlotKind::Op;
            slot.node = static_cast<node_id_t>(root);
            slot.from = static_cast<uint8_t>(j);
            for (size_t a = 0; a < j; a++) {
                LoopSlot const &other = graphcode_.loop_slots_[first_slot + a];
                if (other.kind == LoopSlotKind::Op && other.node == root) {
                    slot.from = static_cast<uint8_t>(a);
                    break;
                }
            }
            // Its data is in a region, not in the body's other memory
            if (slot.from == j) {
                body_bytes_ -= sizes[j];
            }
        }
        else {
            slot.kind = LoopSlotKind::Fixed;
            slot.node = id;
        }
        graphcode_.loop_slots_.push_back(slot);
    }

    // The loop's memory, after that of the nodes before it
    uint64_t const loop_bytes =
        arena_bytes(dtype_size(Dtype::uint16)) + regions_bytes + body_bytes_;
    if (ARENA_SIZE - memory_usage_ < loop_bytes) {
        return GraphEvalError::OutOfMemory;
    }

    // Afterwards its body's nodes can't be read, and only its value keeps
    // memory, where the loop's started
    unreadable_.resize(value_id, 0);
    std::fill(
        unreadable_.begin() + static_cast<std::ptrdiff_t>(k),
        unreadable_.end(),
        uint8_t{1});
    TensorType const value_type =
        graphcode_.tensor_types_[output_ids[n_inputs]];
    graphcode_.tensor_types_.push_back(value_type);
    return allocate(value_type);
}

template <bool InBody>
GraphEvalError GraphcodeValidator::validate_ops(size_t const n_ops)
{
    for (size_t i = 0; i < n_ops; i++) {
        Opcode opcode;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, opcode));
        // The node's type is written once, in place, by its validate_op
        TensorType &type = graphcode_.tensor_types_.emplace_back();
        GraphEvalError const error =
            visit_op(opcode, [&]<Opcode Op>() -> GraphEvalError {
                if constexpr (Op == Opcode::Loop) {
                    if constexpr (InBody) {
                        // No nested LOOPs
                        return GraphEvalError::InvalidOp;
                    }
                    else {
                        // It appends its other entries and counts its memory
                        // itself
                        return validate_op<Op>(type);
                    }
                }
                else {
                    MONAD_GRAPH_EVAL_TRY(validate_op<Op>(type));
                    if constexpr (InBody) {
                        // Checked against the arena at the end of the body,
                        // once it's known which nodes feed carried outputs,
                        // whose data is in regions instead
                        auto root = static_cast<uint32_t>(
                            graphcode_.tensor_types_.size() - 1);
                        if constexpr (Op == Opcode::Reshape) {
                            root = view_input_ >= first_body_
                                       ? body_nodes_[view_input_ - first_body_]
                                             .root
                                       : view_input_;
                        }
                        body_nodes_.push_back({root, op_allocates<Op>});
                        if constexpr (op_allocates<Op>) {
                            body_bytes_ += arena_bytes(type.size_bytes());
                        }
                        return GraphEvalError::Success;
                    }
                    else if constexpr (op_allocates<Op>) {
                        return allocate(type);
                    }
                    else {
                        return GraphEvalError::Success;
                    }
                }
            });
        if (MONAD_UNLIKELY(error != GraphEvalError::Success)) {
            return error;
        }
    }
    return GraphEvalError::Success;
}

GraphEvalError GraphcodeValidator::validate()
{
    MONAD_GRAPH_EVAL_TRY(expect_next<GRAPH_MAGIC>(code_));
    // V1 is the only currently supported version.
    MONAD_GRAPH_EVAL_TRY(expect_next<GraphcodeVersion::V1>(code_));
    uint8_t n_inputs;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_inputs));
    graphcode_.n_inputs_ = n_inputs;
    if (graphcode_.n_inputs_ > MAX_GRAPH_INPUTS) {
        return GraphEvalError::GraphValidationError;
    }

    for (size_t i = 0; i < graphcode_.n_inputs_; i++) {
        TensorType &type = graphcode_.tensor_types_.emplace_back();
        MONAD_GRAPH_EVAL_TRY(read_next(code_, type));
        MONAD_GRAPH_EVAL_TRY(allocate(type));
    }

    uint8_t n_outputs;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_outputs));
    if (n_outputs > MAX_GRAPH_OUTPUTS) {
        return GraphEvalError::GraphValidationError;
    }
    for (size_t i = 0; i < n_outputs; i++) {
        node_id_t output_id;
        MONAD_GRAPH_EVAL_TRY(read_next(code_, output_id));
        graphcode_.output_ids_.push_back(output_id);
    }

    uint16_t n_ops;
    MONAD_GRAPH_EVAL_TRY(read_next(code_, n_ops));
    graphcode_.n_ops_ = n_ops;
    if (graphcode_.n_ops_ > MAX_GRAPH_OPS) {
        return GraphEvalError::GraphValidationError;
    }
    total_ops_ = graphcode_.n_ops_;

    graphcode_.ops_ = code_.data();

    // Room for the inputs' and top-level ops' types at once, so the vector
    // doesn't grow to up to twice what they take. Every op takes at least its
    // opcode byte, so code that claims more ops than it has bytes left gets
    // room for no more than that, even while it's being validated. A LOOP's
    // body nodes, which n_ops doesn't count, may still make it grow
    size_t const max_nodes = graphcode_.n_inputs_ +
                             std::min<size_t>(graphcode_.n_ops_, code_.size());
    graphcode_.tensor_types_.reserve(max_nodes);

    MONAD_GRAPH_EVAL_TRY(validate_ops<false>(graphcode_.n_ops_));

    if (!code_.empty()) {
        return GraphEvalError::GraphValidationError;
    }
    // Every id must fit in a node_id_t, as validate_op<Loop> checks for its
    // own
    if (graphcode_.tensor_types_.size() >
        size_t{std::numeric_limits<node_id_t>::max()} + 1) {
        return GraphEvalError::GraphValidationError;
    }
    // The outputs, checked once every node is known: any node that can be
    // read at the end, so not a LOOP's body node
    for (auto const output_id : graphcode_.output_ids_) {
        if (output_id >= graphcode_.tensor_types_.size() ||
            !readable(output_id)) {
            return GraphEvalError::GraphValidationError;
        }
    }
    return GraphEvalError::Success;
}

Graphcode validate(std::span<uint8_t const> code)
{
    return GraphcodeValidator::validate(code);
}

MONAD_GRAPH_EVAL_NAMESPACE_END
