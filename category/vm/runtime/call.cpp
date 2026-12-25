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
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/bin.hpp>
#include <category/vm/runtime/call.hpp>
#include <category/vm/runtime/host_calls.hpp>
#include <category/vm/runtime/inline_policy.hpp>
#include <category/vm/runtime/transmute.hpp>
#include <category/vm/runtime/types.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>

namespace monad::vm::runtime
{
    inline uint32_t message_flags(
        uint32_t env_flags, bool const static_call,
        bool const delegation_indicator)
    {
        if (static_call) {
            env_flags = std::to_underlying(CallFlags::Static);
        }

        if (delegation_indicator) {
            env_flags |= std::to_underlying(CallFlags::Delegated);
        }
        else {
            env_flags &= ~std::to_underlying(CallFlags::Delegated);
        }

        return env_flags;
    }

    template <Traits traits>
    MONAD_VM_CALL_IMPL_INLINE uint256_t call_impl(
        Context *ctx, uint256_t const &gas_word, uint256_t const &address,
        bool const has_value, bytes32_t const &value,
        uint256_t const &args_offset_word, uint256_t const &args_size_word,
        uint256_t const &ret_offset_word, uint256_t const &ret_size_word,
        CallKind const call_kind, bool const static_call,
        int64_t const remaining_block_base_gas)
    {
        static_assert(traits::evm_rev() >= EvmRevision::Berlin);

        ctx->env.clear_return_data();

        auto const args_size = ctx->get_memory_offset(args_size_word);
        auto const args_offset = (*args_size > 0)
                                     ? ctx->get_memory_offset(args_offset_word)
                                     : bin<0>;

        auto const ret_size = ctx->get_memory_offset(ret_size_word);
        auto const ret_offset =
            (*ret_size > 0) ? ctx->get_memory_offset(ret_offset_word) : bin<0>;

        ctx->expand_memory<traits>(
            max(args_offset + args_size, ret_offset + ret_size));

        auto const dest_address = address_from_uint256(address);

        auto const access_status =
            host_calls::access_account<traits>(*ctx, dest_address);
        if (access_status == AccessStatus::Cold) {
            ctx->deduct_gas(traits::cold_account_cost());
        }

        // Charge the value-transfer cost before the EIP-7702 delegation
        // lookup below, which reads the callee's code. revm charges it first
        // and does not load a cold callee the frame cannot pay for, so a
        // witness built from revm has no proof for that account.
        if (has_value) {
            ctx->gas_remaining -= 9000;
            if (MONAD_UNLIKELY(
                    ctx->gas_remaining + remaining_block_base_gas < 0)) {
                ctx->exit(StatusCode::OutOfGas);
            }
            if (MONAD_UNLIKELY(
                    call_kind == CallKind::Call &&
                    (ctx->env.flags & std::to_underlying(CallFlags::Static)))) {
                ctx->exit(StatusCode::Error);
            }
        }

        // EIP-7702: if the code address starts with 0xEF0100, then treat it
        // as a delegated call in the context of the current authority. Keep
        // the delegate alive until the message copies its address.
        auto const delegate_address = [&]() -> std::optional<Address> {
            if constexpr (traits::eip_7702_active()) {
                return host_calls::resolve_delegation<traits>(
                    *ctx, dest_address);
            }
            return std::nullopt;
        }();
        if (delegate_address) {
            auto const access_status =
                host_calls::access_account<traits>(*ctx, *delegate_address);
            ctx->gas_remaining -= (access_status == AccessStatus::Cold
                                       ? traits::cold_account_cost()
                                       : 0) +
                                  100;
        }

        // The message copies these addresses; bind them by reference.
        Address const &code_address =
            delegate_address ? *delegate_address : dest_address;

        Address const &recipient = (call_kind == CallKind::Call || static_call)
                                       ? dest_address
                                       : ctx->env.recipient;

        Address const &sender = (call_kind == CallKind::DelegateCall)
                                    ? ctx->env.sender
                                    : ctx->env.recipient;

        if (call_kind == CallKind::Call) {
            if (has_value && !ctx->host->account_exists(dest_address)) {
                ctx->gas_remaining -= 25000;
            }
        }

        auto const gas_left_here =
            ctx->gas_remaining + remaining_block_base_gas;

        if (MONAD_UNLIKELY(gas_left_here < 0)) {
            ctx->exit(StatusCode::OutOfGas);
        }

        auto gas = clamp_cast<int64_t>(gas_word);

        gas = std::min(gas, gas_left_here - (gas_left_here / 64));

        if (has_value) {
            gas += 2300;
            ctx->gas_remaining += 2300;
        }

        if (MONAD_UNLIKELY(ctx->env.depth >= 1024)) {
            return 0;
        }

        auto const message = Message{
            .kind = call_kind,
            .flags = message_flags(
                static_cast<uint32_t>(ctx->env.flags),
                static_call,
                delegate_address.has_value() &&
                    *delegate_address != dest_address),
            .depth = static_cast<int32_t>(ctx->env.depth + 1),
            .gas = gas,
            .recipient = recipient,
            .sender = sender,
            .input_data =
                (*args_size > 0) ? ctx->memory.data + *args_offset : nullptr,
            .input_size = *args_size,
            .value = value,
            .create2_salt = ctx->env.create2_salt,
            .code_address = code_address,
            .memory_handle = ctx->memory.data_handle,
            .memory = ctx->memory.data + ctx->memory.size,
            .memory_capacity = ctx->memory.capacity - ctx->memory.size,
        };

        auto const outcome = host_calls::call<traits>(*ctx, message);

        // Unwind the stack after setting return data, so that return data
        // is deallocated by the `Environment` destructor.
        ctx->propagate_stack_unwind();

        // Propagate a child frame's timeout so that it times out the whole
        // transaction.
        if (MONAD_UNLIKELY(outcome.status_code == CallStatus::Timeout)) {
            ctx->exit(StatusCode::Timeout);
        }

        ctx->deduct_gas(gas - outcome.gas_left);
        ctx->gas_refund += outcome.gas_refund;

        auto const copy_size =
            std::min(static_cast<size_t>(*ret_size), outcome.output_size);
        std::copy_n(
            outcome.output_data, copy_size, ctx->memory.data + *ret_offset);

        return (outcome.status_code == CallStatus::Success) ? 1 : 0;
    }

    EXPLICIT_TRAITS(call_impl);

    template <Traits traits>
    void call(
        Context *ctx, uint256_t *result_ptr, uint256_t const *gas_ptr,
        uint256_t const *address_ptr, uint256_t const *value_ptr,
        uint256_t const *args_offset_ptr, uint256_t const *args_size_ptr,
        uint256_t const *ret_offset_ptr, uint256_t const *ret_size_ptr,
        int64_t const remaining_block_base_gas)
    {
        *result_ptr = call_impl<traits>(
            ctx,
            *gas_ptr,
            *address_ptr,
            *value_ptr != 0,
            store_be_as<bytes32_t>(*value_ptr),
            *args_offset_ptr,
            *args_size_ptr,
            *ret_offset_ptr,
            *ret_size_ptr,
            CallKind::Call,
            false,
            remaining_block_base_gas);
    }

    EXPLICIT_TRAITS(call);

    template <Traits traits>
    void callcode(
        Context *ctx, uint256_t *result_ptr, uint256_t const *gas_ptr,
        uint256_t const *address_ptr, uint256_t const *value_ptr,
        uint256_t const *args_offset_ptr, uint256_t const *args_size_ptr,
        uint256_t const *ret_offset_ptr, uint256_t const *ret_size_ptr,
        int64_t const remaining_block_base_gas)
    {
        *result_ptr = call_impl<traits>(
            ctx,
            *gas_ptr,
            *address_ptr,
            *value_ptr != 0,
            store_be_as<bytes32_t>(*value_ptr),
            *args_offset_ptr,
            *args_size_ptr,
            *ret_offset_ptr,
            *ret_size_ptr,
            CallKind::CallCode,
            false,
            remaining_block_base_gas);
    }

    EXPLICIT_TRAITS(callcode);

    template <Traits traits>
    void delegatecall(
        Context *ctx, uint256_t *result_ptr, uint256_t const *gas_ptr,
        uint256_t const *address_ptr, uint256_t const *args_offset_ptr,
        uint256_t const *args_size_ptr, uint256_t const *ret_offset_ptr,
        uint256_t const *ret_size_ptr, int64_t const remaining_block_base_gas)
    {
        *result_ptr = call_impl<traits>(
            ctx,
            *gas_ptr,
            *address_ptr,
            false,
            ctx->env.value,
            *args_offset_ptr,
            *args_size_ptr,
            *ret_offset_ptr,
            *ret_size_ptr,
            CallKind::DelegateCall,
            false,
            remaining_block_base_gas);
    }

    EXPLICIT_TRAITS(delegatecall);

    template <Traits traits>
    void staticcall(
        Context *ctx, uint256_t *result_ptr, uint256_t const *gas_ptr,
        uint256_t const *address_ptr, uint256_t const *args_offset_ptr,
        uint256_t const *args_size_ptr, uint256_t const *ret_offset_ptr,
        uint256_t const *ret_size_ptr, int64_t const remaining_block_base_gas)
    {
        static_assert(traits::evm_rev() >= EvmRevision::Constantinople);

        *result_ptr = call_impl<traits>(
            ctx,
            *gas_ptr,
            *address_ptr,
            false,
            bytes32_t{},
            *args_offset_ptr,
            *args_size_ptr,
            *ret_offset_ptr,
            *ret_size_ptr,
            CallKind::Call,
            true,
            remaining_block_base_gas);
    }

    EXPLICIT_TRAITS(staticcall);
}
