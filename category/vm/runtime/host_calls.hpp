// Copyright (C) 2025-26 Category Labs, Inc.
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

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/types.hpp>

#include <cstddef>
#include <cstdint>
#include <optional>

// The runtime's calls into the execution host, through the vm::Host virtuals.
// The guest's shadow of this header, zkvm/category/vm/runtime/host_calls.hpp,
// calls its one concrete host directly.

namespace monad::vm::runtime::host_calls
{
    // A call's result. Its output is already the caller's return data.
    struct CallOutcome
    {
        int64_t gas_left;
        int64_t gas_refund;
        uint8_t const *output_data;
        size_t output_size;
        bool success;
    };

    template <Traits traits>
    [[gnu::always_inline]] inline AccessStatus
    access_account(Context &ctx, Address const &address)
    {
        return ctx.host->access_account(address);
    }

    template <Traits traits>
    [[gnu::always_inline]] inline std::optional<Address>
    resolve_delegation(Context &ctx, Address const &address)
    {
        return ctx.host->resolve_delegation(address);
    }

    // Make the call, then hand its output to ctx.env as return data.
    template <Traits traits>
    [[gnu::always_inline]] inline CallOutcome
    call(Context &ctx, Message const &message)
    {
        auto const result = ctx.host->call(message).release_raw();

        ctx.env.set_return_data(result.output_data, result.output_size);

        return {
            result.gas_left,
            result.gas_refund,
            result.output_data,
            result.output_size,
            result.status_code == CallStatus::Success};
    }

    // SLOAD: warm the slot, charge a cold access, then read it.
    template <Traits traits>
    [[gnu::always_inline]] inline void
    load_storage(Context &ctx, bytes32_t const &key, uint256_t &result)
    {
        auto const access_status =
            ctx.host->access_storage(ctx.env.recipient, key);
        if (access_status == AccessStatus::Cold) {
            ctx.deduct_gas(traits::cold_storage_cost());
        }

        auto const value = ctx.host->get_storage(ctx.env.recipient, key);

        result = load_be<uint256_t>(value);
    }

    // SSTORE before MIP-8: warm the slot, charge cold_cost if it was cold,
    // then write it.
    template <Traits traits>
    [[gnu::always_inline]] inline StorageStatus store_storage(
        Context &ctx, bytes32_t const &key, bytes32_t const &value,
        int64_t const cold_cost)
    {
        auto const access_status =
            ctx.host->access_storage(ctx.env.recipient, key);
        if (access_status == AccessStatus::Cold) {
            ctx.deduct_gas(cold_cost);
        }

        return ctx.host->set_storage(ctx.env.recipient, key, value);
    }

    [[gnu::always_inline]] inline bytes32_t
    get_transient_storage(Context const &ctx, bytes32_t const &key)
    {
        return ctx.host->get_transient_storage(ctx.env.recipient, key);
    }

    [[gnu::always_inline]] inline void set_transient_storage(
        Context &ctx, bytes32_t const &key, bytes32_t const &value)
    {
        ctx.host->set_transient_storage(ctx.env.recipient, key, value);
    }

    [[gnu::always_inline]] inline TxContext const *
    get_tx_context(Host const &host)
    {
        return host.get_tx_context();
    }

    [[gnu::always_inline]] inline uint256_t
    get_balance(Context const &ctx, Address const &address)
    {
        return ctx.host->get_balance(address);
    }

    [[gnu::always_inline]] inline size_t
    get_code_size(Context const &ctx, Address const &address)
    {
        return ctx.host->get_code_size(address);
    }

    [[gnu::always_inline]] inline void emit_log(
        Context &ctx, uint8_t const *const data, size_t const data_size,
        bytes32_t const topics[], size_t const num_topics)
    {
        ctx.host->emit_log(
            ctx.env.recipient, data, data_size, topics, num_topics);
    }
}
