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

#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/gas_profile.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/bin.hpp>
#include <category/vm/runtime/create.hpp>
#include <category/vm/runtime/transmute.hpp>
#include <category/vm/runtime/types.hpp>

#include <cstdint>
#include <utility>

namespace monad::vm::runtime
{
    consteval Bin<2> create_code_word_cost(bool const eip_3860_active)
    {
        return eip_3860_active ? bin<2> : bin<0>;
    }

    consteval Bin<4> create2_code_word_cost(bool const eip_3860_active)
    {
        return eip_3860_active ? bin<8> : bin<6>;
    }

    template <Traits traits>
    uint256_t create_impl(
        Context *ctx, uint256_t const &value, uint256_t const &offset_word,
        uint256_t const &size_word, uint256_t const &salt_word,
        CallKind const kind, int64_t const remaining_block_base_gas)
    {
        static_assert(traits::evm_rev() >= EvmRevision::TangerineWhistle);

        if (MONAD_UNLIKELY(
                ctx->env.flags & std::to_underlying(CallFlags::Static))) {
            ctx->exit(StatusCode::Error);
        }

        if constexpr (
            traits::eip_7702_active() &&
            !traits::can_create_inside_delegated()) {
            if (ctx->host->resolve_delegation(ctx->env.recipient)) {
                ctx->exit(StatusCode::Error);
            }
        }

        ctx->env.clear_return_data();

        Memory::Offset offset;
        auto const size = ctx->get_memory_offset(size_word);

        if (*size > 0) {
            offset = ctx->get_memory_offset(offset_word);
            ctx->expand_memory<traits>(offset + size);
        }

        if constexpr (traits::eip_3860_active()) {
            if (MONAD_UNLIKELY(*size > traits::max_initcode_size())) {
                ctx->exit(StatusCode::OutOfGas);
            }
        }

        auto const min_words = shr_ceil<5>(size);
        auto const word_cost =
            (kind == CallKind::Create2)
                ? create2_code_word_cost(traits::eip_3860_active())
                : create_code_word_cost(traits::eip_3860_active());

        ctx->deduct_gas(gas_profile::tag(
            kind == CallKind::Create2 ? gas_profile::Create2Words
                                      : gas_profile::CreateWords,
            *min_words,
            min_words * word_cost));

        if (MONAD_UNLIKELY(ctx->env.depth >= 1024)) {
            return 0;
        }

        auto gas = ctx->gas_remaining + remaining_block_base_gas;
        gas = gas - (gas / 64);

        auto const message = Message{
            .kind = kind,
            .flags = 0,
            .depth = ctx->env.depth + 1,
            .gas = gas,
            .recipient = {},
            .sender = ctx->env.recipient,
            .input_data = (*size > 0) ? ctx->memory.data + *offset : nullptr,
            .input_size = *size,
            .value = store_be_as<bytes32_t>(value),
            .create2_salt = store_be_as<bytes32_t>(salt_word),
            .code_address = {},
            .memory_handle = ctx->memory.data_handle,
            .memory = ctx->memory.data + ctx->memory.size,
            .memory_capacity = ctx->memory.capacity - ctx->memory.size,
        };

        auto const result = ctx->host->call(message).release_raw();

        ctx->env.set_return_data(result.output_data, result.output_size);

        // Unwind the stack after setting return data, so that return data
        // is deallocated by the `Environment` destructor.
        ctx->propagate_stack_unwind();

        // Propagate a child frame's timeout so that it times out the whole
        // transaction.
        if (MONAD_UNLIKELY(result.status_code == CallStatus::Timeout)) {
            ctx->exit(StatusCode::Timeout);
        }

        ctx->deduct_gas(gas - result.gas_left);
        ctx->gas_refund += result.gas_refund;

        return (result.status_code == CallStatus::Success)
                   ? uint256_from_address(result.create_address)
                   : 0;
    }

    EXPLICIT_TRAITS(create_impl);

    template <Traits traits>
    void create(
        Context *ctx, uint256_t *result_ptr, uint256_t const *value_ptr,
        uint256_t const *offset_ptr, uint256_t const *size_ptr,
        int64_t const remaining_block_base_gas)
    {
        *result_ptr = create_impl<traits>(
            ctx,
            *value_ptr,
            *offset_ptr,
            *size_ptr,
            0,
            CallKind::Create,
            remaining_block_base_gas);
    }

    EXPLICIT_TRAITS(create);

    template <Traits traits>
    void create2(
        Context *ctx, uint256_t *result_ptr, uint256_t const *value_ptr,
        uint256_t const *offset_ptr, uint256_t const *size_ptr,
        uint256_t const *salt_ptr, int64_t const remaining_block_base_gas)
    {
        *result_ptr = create_impl<traits>(
            ctx,
            *value_ptr,
            *offset_ptr,
            *size_ptr,
            *salt_ptr,
            CallKind::Create2,
            remaining_block_base_gas);
    }

    EXPLICIT_TRAITS(create2);
}
