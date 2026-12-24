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

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/cases.hpp>
#include <category/core/likely.h>
#include <category/core/runtime/non_temporal_memory.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/bin.hpp>
#include <category/vm/runtime/memory_buffer.hpp>
#include <category/vm/runtime/output_buffer.hpp>
#include <category/vm/runtime/transmute.hpp>
#include <category/vm/runtime/types.hpp>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>
#include <type_traits>
#include <variant>

using namespace monad::vm::runtime;

static_assert(sizeof(Bin<31>) == sizeof(uint32_t));
static_assert(alignof(Bin<31>) == alignof(uint32_t));
static_assert(std::is_standard_layout_v<Bin<31>>);

extern "C" void monad_vm_runtime_increase_capacity(
    Context *const ctx, uint32_t const old_size, Bin<30> const new_size)
{
    MONAD_DEBUG_ASSERT((*new_size & 31) == 0);
    MONAD_DEBUG_ASSERT(old_size < *new_size);

    Bin<30> const parent_total_size = ctx->memory.parent_total_size();

    Bin<31> const old_total_size =
        parent_total_size + Bin<30>::unsafe_from(old_size);
    Bin<31> const new_total_size = parent_total_size + new_size;

    MONAD_DEBUG_ASSERT((*new_total_size & 31) == 0);

    Bin<32> const new_total_capacity = shl<1>(new_total_size);

    MONAD_DEBUG_ASSERT((*new_total_capacity & 31) == 0);

    // Only the bytes up to the frame's capacity are known to be zero: a
    // returning child zeroes what it used, and a reused buffer is zeroed up to
    // the capacity requested. When the buffer already holds the new total,
    // extend the capacity in place and zero just the part it adds.
    std::size_t const physical =
        memory_buffer_capacity(ctx->memory.data_handle);
    if (MONAD_UNLIKELY(physical >= *new_total_size)) {
        std::size_t const zeroed_end =
            *parent_total_size + ctx->memory.capacity;
        std::size_t const new_end =
            std::min<std::size_t>(physical, *new_total_capacity);
        MONAD_DEBUG_ASSERT(zeroed_end < *new_total_size);
        non_temporal_bzero(
            ctx->memory.data_handle + zeroed_end, new_end - zeroed_end);
        ctx->memory.capacity =
            static_cast<uint32_t>(new_end - *parent_total_size);
        return;
    }

    auto *const new_handle = allocate_memory_buffer(*new_total_capacity);
    MONAD_ASSERT(new_handle);

    non_temporal_memcpy(new_handle, ctx->memory.data_handle, *old_total_size);
    non_temporal_bzero(
        new_handle + *old_total_size, *new_total_capacity - *old_total_size);

    ctx->memory.release();
    ctx->memory.capacity = *new_total_capacity - *parent_total_size;
    ctx->memory.data_handle = new_handle;
    ctx->memory.data = new_handle + *parent_total_size;
}

namespace monad::vm::runtime
{
    Context Context::from(
        Host &host, Message const *const msg,
        std::span<uint8_t const> const code) noexcept
    {
        return Context{
            .host = &host,
            .gas_remaining = msg->gas,
            .gas_refund = 0,
            .env =
                {
                    .flags = msg->flags,
                    .depth = msg->depth,
                    .recipient = msg->recipient,
                    .sender = msg->sender,
                    .value = msg->value,
                    .create2_salt = msg->create2_salt,
                    .input_data = msg->input_data,
                    .code = code.data(),
                    .return_data = {},
                    .input_data_size = static_cast<uint32_t>(msg->input_size),
                    .code_size = static_cast<uint32_t>(code.size()),
                    .return_data_size = 0,
                    .tx_context = host.get_tx_context(),
                },
            .result = {},
            .memory =
                Memory(msg->memory_handle, msg->memory, msg->memory_capacity),
        };
    }

    Context Context::empty(
        uint8_t *const memory_handle, uint32_t const memory_capacity) noexcept
    {
        return Context{
            .host = nullptr,
            .gas_remaining = 0,
            .gas_refund = 0,
            .env =
                {
                    .flags = 0,
                    .depth = 0,
                    .recipient = Address{},
                    .sender = Address{},
                    .value = bytes32_t{},
                    .create2_salt = bytes32_t{},
                    .input_data = nullptr,
                    .code = {},
                    .return_data = {},
                    .input_data_size = 0,
                    .code_size = 0,
                    .return_data_size = 0,
                    .tx_context = {},
                },
            .result = {},
            .memory = Memory(memory_handle, memory_handle, memory_capacity),
        };
    }

    void
    Context::increase_capacity(uint32_t const old_size, Bin<30> const new_size)
    {
        monad_vm_runtime_increase_capacity(this, old_size, new_size);
    }

    template <Traits traits>
    std::variant<std::span<uint8_t const>, CallStatus>
    Context::copy_result_data()
    {
        if (gas_remaining < 0) {
            return CallStatus::OutOfGas;
        }

        auto const size_word = std::bit_cast<uint256_t>(result.size);
        if (!is_bounded_by_bits<Memory::offset_bits>(size_word)) {
            return CallStatus::OutOfGas;
        }

        auto const size =
            Memory::Offset::unsafe_from(static_cast<uint32_t>(size_word));
        if (*size == 0) {
            return std::span<uint8_t const>({});
        }

        auto const offset_word = std::bit_cast<uint256_t>(result.offset);
        if (!is_bounded_by_bits<Memory::offset_bits>(offset_word)) {
            return CallStatus::OutOfGas;
        }

        auto const offset =
            Memory::Offset::unsafe_from(static_cast<uint32_t>(offset_word));

        auto const memory_end = offset + size;

        // We want to avoid preallocating the output buffer: if we run out of
        // gas, then we need to immediately free the buffer if it was allocated
        // ahead of time, which is inefficient. To keep the gas check in-line as
        // a single subtraction and comparison with zero, we use this lambda to
        // deduplicate the two cases in which we need to allocate an output
        // buffer (when the memory is already big enough, and when we've paid
        // the cost of a necessary expansion).
        uint8_t *output_buf = nullptr;
        auto allocate_output_buf = [this, size] {
            return allocate_call_output(*size, env.depth);
        };

        if (*memory_end <= memory.size) {
            output_buf = allocate_output_buf();
            std::memcpy(output_buf, memory.data + *offset, *size);
        }
        else {
            if (MONAD_UNLIKELY(!is_memory_size_in_bound<traits>(memory_end))) {
                // Return out-of-gas error code, similar to when an
                // `is_bounded_by_bits` check fails.
                return CallStatus::OutOfGas;
            }

            auto const memory_cost =
                Context::memory_cost_from_word_count<traits>(
                    Context::memory_size_to_word_count(memory_end));
            gas_remaining -= memory_cost - memory.cost;

            if (gas_remaining < 0) {
                return CallStatus::OutOfGas;
            }

            output_buf = allocate_output_buf();

            if (*offset < memory.size) {
                auto const n = memory.size - *offset;
                std::memcpy(output_buf, memory.data + *offset, n);
                std::memset(output_buf + n, 0, *memory_end - memory.size);
            }
            else {
                std::memset(output_buf, 0, *size);
            }
        }

        return std::span{output_buf, *size};
    }

    EXPLICIT_TRAITS_MEMBER(Context::copy_result_data);

    template <Traits traits>
    vm::Result Context::copy_to_result()
    {
        using enum StatusCode;

        if (MONAD_UNLIKELY(result.status == Error)) {
            return vm::Result{CallStatus::Failure};
        }
        if (MONAD_UNLIKELY(result.status == OutOfGas)) {
            return vm::Result{CallStatus::OutOfGas};
        }
        if (MONAD_UNLIKELY(result.status == Timeout)) {
            return vm::Result{CallStatus::Timeout};
        }

        MONAD_DEBUG_ASSERT(result.status == Success || result.status == Revert);

        return std::visit(
            Cases{
                [](CallStatus ec) { return vm::Result{ec}; },
                [this](std::span<uint8_t const> output) {
                    return vm::Result{vm::RawResult{
                        .status_code = result.status == Success
                                           ? CallStatus::Success
                                           : CallStatus::Revert,
                        .gas_left = gas_remaining,
                        .gas_refund = result.status == Success ? gas_refund : 0,
                        .output_data = output.data(),
                        .output_size = output.size(),
                        .create_address = {},
                    }};
                }},
            copy_result_data<traits>());
    }

    EXPLICIT_TRAITS_MEMBER(Context::copy_to_result);
}
