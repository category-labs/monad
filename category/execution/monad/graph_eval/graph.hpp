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

#include "category/execution/monad/graph_eval/constants.hpp"
#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/execution/monad/graph_eval/config.hpp>
#include <category/execution/monad/graph_eval/graph_eval_error.hpp>
#include <category/execution/monad/graph_eval/tensor.hpp>
#include <category/execution/monad/graph_eval/types.hpp>

#include <boost/outcome/try.hpp>

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>
#include <tuple>
#include <type_traits>
#include <utility>
#include <variant>

MONAD_GRAPH_EVAL_NAMESPACE_BEGIN

//
// Reading graphcode, for validation. Each read_next(input, out) consumes a
// value from the front of `input`, in host byte order, writes it to `out` and
// returns Success, or returns the error that makes the graph invalid, leaving
// `input` and `out` unspecified. They return a GraphEvalError, not a
// Result<T>: a Result's destructor isn't trivial, and GCC calls it out of line
// after every read (FINDINGS.md).
//

// Returns the error `expr`, a GraphEvalError, holds, unless it's Success
#define MONAD_GRAPH_EVAL_TRY(expr)                                             \
    do {                                                                       \
        if (::monad::graph_eval::GraphEvalError const graph_eval_try_error_ =  \
                (expr);                                                        \
            MONAD_UNLIKELY(                                                    \
                graph_eval_try_error_ !=                                       \
                ::monad::graph_eval::GraphEvalError::Success)) {               \
            return graph_eval_try_error_;                                      \
        }                                                                      \
    }                                                                          \
    while (0)

template <typename T>
    requires(std::is_trivially_copyable_v<T>)
[[gnu::always_inline]] inline T
read_next_unchecked(std::span<uint8_t const> &input)
{
    std::remove_cv_t<T> result{};
    std::memcpy(&result, input.data(), sizeof(result));
    input = input.subspan(sizeof(T));
    return result;
}

// Deleted, so that read_next reads only what it's defined for: the dtypes,
// tuples and the types it's overloaded for, below and wherever those types
// are defined
template <typename T>
GraphEvalError read_next(std::span<uint8_t const> &, T &) = delete;

template <dtype_t T>
[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, T &out)
{
    if (MONAD_UNLIKELY(input.size() < sizeof(T))) {
        return GraphEvalError::GraphValidationError;
    }
    out = read_next_unchecked<T>(input);
    return GraphEvalError::Success;
}

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, Dtype &out)
{
    std::underlying_type_t<Dtype> id;
    MONAD_GRAPH_EVAL_TRY(read_next(input, id));
    if (id >
        static_cast<std::underlying_type_t<Dtype>>(Dtype::Last_valid_dtype)) {
        return GraphEvalError::TypeError;
    }
    out = static_cast<Dtype>(id);
    return GraphEvalError::Success;
}

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &, std::monostate &)
{
    return GraphEvalError::Success;
}

// Rank (uint8), then `rank` dimensions (uint16 each), as Shape::make checks
// them
[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, Shape &out)
{
    uint8_t rank;
    MONAD_GRAPH_EVAL_TRY(read_next(input, rank));
    if (rank > MAX_RANK) {
        return GraphEvalError::RankError;
    }
    if (MONAD_UNLIKELY(input.size() < size_t{rank} * sizeof(uint16_t))) {
        return GraphEvalError::GraphValidationError;
    }
    std::array<uint16_t, MAX_RANK> dimensions{};
    for (size_t i = 0; i < rank; i++) {
        dimensions[i] = read_next_unchecked<uint16_t>(input);
    }
    return Shape::make(rank, dimensions, out);
}

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, TensorType &out)
{
    Dtype dtype;
    MONAD_GRAPH_EVAL_TRY(read_next(input, dtype));
    Shape shape;
    MONAD_GRAPH_EVAL_TRY(read_next(input, shape));
    out = TensorType(dtype, shape);
    return GraphEvalError::Success;
}

[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, Address &out)
{
    if (MONAD_UNLIKELY(input.size() < sizeof(out.bytes))) {
        return GraphEvalError::GraphValidationError;
    }
    std::memcpy(out.bytes, input.data(), sizeof(out.bytes));
    input = input.subspan(sizeof(out.bytes));
    return GraphEvalError::Success;
}

template <typename T>
inline constexpr bool is_tuple_v = false;

template <typename... Ts>
inline constexpr bool is_tuple_v<std::tuple<Ts...>> = true;

// Reads the elements in order, stopping at the first error
template <typename T>
    requires(is_tuple_v<T>)
[[gnu::always_inline]] inline GraphEvalError
read_next(std::span<uint8_t const> &input, T &out)
{
    return std::apply(
        [&input](auto &...elements) {
            GraphEvalError error = GraphEvalError::Success;
            (void)((error = read_next(input, elements),
                    error == GraphEvalError::Success) &&
                   ...);
            return error;
        },
        out);
}

// Skips `size` bytes
[[gnu::always_inline]] inline GraphEvalError
skip_next(std::span<uint8_t const> &input, uint64_t const size)
{
    if (MONAD_UNLIKELY(input.size() < size)) {
        return GraphEvalError::GraphValidationError;
    }
    input = input.subspan(static_cast<size_t>(size));
    return GraphEvalError::Success;
}

// Reads a value of `expected`'s type, and fails unless it's `expected`
template <auto expected>
[[gnu::always_inline]] inline GraphEvalError
expect_next(std::span<uint8_t const> &input)
{
    decltype(expected) item;
    MONAD_GRAPH_EVAL_TRY(read_next(input, item));
    if (item != expected) {
        return GraphEvalError::GraphValidationError;
    }
    return GraphEvalError::Success;
}

template <typename T>
[[gnu::always_inline]] inline T take(uint8_t const *&code) = delete;

template <>
[[gnu::always_inline]] inline std::monostate take(uint8_t const *&)
{
    return std::monostate();
}

template <dtype_t T>
[[gnu::always_inline]] inline T take(uint8_t const *&code)
{
    std::remove_cv_t<T> result{};
    std::memcpy(&result, code, sizeof(result));
    code += sizeof(T);
    return result;
}

template <>
[[gnu::always_inline]] inline Dtype take<Dtype>(uint8_t const *&code)
{
    return static_cast<Dtype>(take<std::underlying_type_t<Dtype>>(code));
}

template <>
[[gnu::always_inline]] inline Shape take<Shape>(uint8_t const *&code)
{
    auto const rank = take<uint8_t>(code);
    std::array<uint16_t, MAX_RANK> dimensions{};
    for (size_t i = 0; i < rank; i++) {
        dimensions[i] = take<uint16_t>(code);
    }
    return Shape::checked(rank, dimensions).assume_value();
}

template <>
[[gnu::always_inline]] inline TensorType take<TensorType>(uint8_t const *&code)
{
    auto const dtype = take<Dtype>(code);
    auto const shape = take<Shape>(code);
    return TensorType(dtype, shape);
}

template <>
[[gnu::always_inline]] inline Address take<Address>(uint8_t const *&code)
{
    Address address;
    std::memcpy(address.bytes, code, sizeof(address.bytes));
    code += sizeof(address.bytes);
    return address;
}

// Takes the elements in order. Declared after take<dtype_t T>, which a call in
// a template finds only if it's declared before the template: `code` has no
// associated namespace for argument-dependent lookup to search
template <typename T>
    requires(is_tuple_v<T>)
[[gnu::always_inline]] inline T take(uint8_t const *&code)
{
    // Braces, unlike a function call's arguments, are evaluated in order
    return [&code]<size_t... Is>(std::index_sequence<Is...>) {
        return T{take<std::tuple_element_t<Is, T>>(code)...};
    }(std::make_index_sequence<std::tuple_size_v<T>>{});
}

template <typename T>
[[gnu::always_inline]] inline void skip(uint8_t const *&code) = delete;

template <dtype_t T>
[[gnu::always_inline]] inline void skip(uint8_t const *&code)
{
    code += sizeof(T);
}

template <>
[[gnu::always_inline]] inline void skip<Dtype>(uint8_t const *&code)
{
    skip<std::underlying_type_t<Dtype>>(code);
}

template <>
[[gnu::always_inline]] inline void skip<Shape>(uint8_t const *&code)
{
    auto const rank = take<uint8_t>(code);
    code += size_t{rank} * sizeof(uint16_t);
}

template <>
[[gnu::always_inline]] inline void skip<TensorType>(uint8_t const *&code)
{
    skip<Dtype>(code);
    skip<Shape>(code);
}

[[gnu::always_inline]] inline void
skip_bytes(uint8_t const *&code, size_t bytes)
{
    code += bytes;
}

MONAD_GRAPH_EVAL_NAMESPACE_END
