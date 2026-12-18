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
#include <utility>

// Guest shadow of category/vm/runtime/host_calls.hpp. The witness always runs
// StateHost<traits>: the guest_* functions, defined next to it in
// zkvm/guest/host_calls.cpp, call it without virtual dispatch, so the compiler
// can inline its methods. The gas self-test runs the interpreter against
// other hosts, so its build takes the host's calls instead.

namespace monad::vm::runtime
{
    // An SSTORE's previous access status and storage status.
    struct SstoreStatus
    {
        AccessStatus access;
        StorageStatus storage;
    };

    // Warm the slot and return its previous access status. Read the slot into
    // value only if it was warm or can_pay_cold_access is true. Out of line,
    // like the runtime calls of inline_policy.hpp: its body is larger than
    // the SLOAD handler's fixed-size slot in the interpreter.
    template <Traits traits>
    [[gnu::noinline]] AccessStatus guest_sload_into(
        Host &, Address const &, bytes32_t const &key, bool can_pay_cold_access,
        uint256_t &value) noexcept;

    // Warm the slot and return its previous access status. Write value only if
    // the slot was warm or can_pay_cold_access is true. Out of line for the
    // same reason: its body is larger than the SSTORE handler's slot.
    template <Traits traits>
    [[gnu::noinline]] SstoreStatus guest_sstore_into(
        Host &, Address const &, bytes32_t const &key, bytes32_t const &value,
        bool can_pay_cold_access) noexcept;

    template <Traits traits>
    AccessStatus guest_access_account(Host &, Address const &) noexcept;

    template <Traits traits>
    vm::Result guest_call(Host &, Message const &) noexcept;

    bytes32_t guest_get_transient_storage(
        Host const &, Address const &, bytes32_t const &key) noexcept;

    void guest_set_transient_storage(
        Host &, Address const &, bytes32_t const &key,
        bytes32_t const &value) noexcept;

    TxContext const *guest_get_tx_context(Host const &) noexcept;

    size_t guest_get_code_size(Host const &, Address const &) noexcept;

    uint256_t guest_get_balance(Host const &, Address const &) noexcept;

    void guest_emit_log(
        Host &, Address const &, uint8_t const *data, size_t data_size,
        bytes32_t const topics[], size_t num_topics) noexcept;

    std::optional<Address>
    guest_delegate_of(Host const &, Address const &) noexcept;
}

#if defined(MONAD_ZKVM_GAS_SELFTEST)
    // zkvm/guest/test/deferred_gas_test.cpp: calls through the vm::Host
    // virtuals.
    #include_next <category/vm/runtime/host_calls.hpp>
#else
namespace monad::vm::runtime::host_calls
{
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
        return guest_access_account<traits>(*ctx.host, address);
    }

    template <Traits traits>
    [[gnu::always_inline]] inline std::optional<Address>
    resolve_delegation(Context &ctx, Address const &address)
    {
        return guest_delegate_of(*ctx.host, address);
    }

    template <Traits traits>
    [[gnu::always_inline]] inline CallOutcome
    call(Context &ctx, Message const &message)
    {
        // Read fields in place: release_raw's 64-byte RawResult copy is a DMA
        // copy on ZisK. The environment takes the output buffer, so result's
        // destructor frees nothing; it runs here, before call_impl can unwind.
        auto result = guest_call<traits>(*ctx.host, message);
        auto const *const output_data =
            std::exchange(result.output_data, nullptr);

        ctx.env.set_return_data(output_data, result.output_size);

        return {
            result.gas_left,
            result.gas_refund,
            output_data,
            result.output_size,
            result.status_code == CallStatus::Success};
    }

    template <Traits traits>
    [[gnu::always_inline]] inline void
    load_storage(Context &ctx, bytes32_t const &key, uint256_t &result)
    {
        // Skip the read if cold-access gas is insufficient; deduct_gas then
        // exits before result is used.
        if (guest_sload_into<traits>(
                *ctx.host,
                ctx.env.recipient,
                key,
                ctx.gas_remaining >= traits::cold_storage_cost(),
                result) == AccessStatus::Cold) {
            ctx.deduct_gas(traits::cold_storage_cost());
        }
    }

    template <Traits traits>
    [[gnu::always_inline]] inline StorageStatus store_storage(
        Context &ctx, bytes32_t const &key, bytes32_t const &value,
        int64_t const cold_cost)
    {
        // An unaffordable cold write was skipped; deduct_gas exits before the
        // storage status is used.
        auto const [access_status, storage_status] = guest_sstore_into<traits>(
            *ctx.host,
            ctx.env.recipient,
            key,
            value,
            ctx.gas_remaining >= cold_cost);
        if (access_status == AccessStatus::Cold) {
            ctx.deduct_gas(cold_cost);
        }
        return storage_status;
    }

    [[gnu::always_inline]] inline bytes32_t
    get_transient_storage(Context const &ctx, bytes32_t const &key)
    {
        return guest_get_transient_storage(*ctx.host, ctx.env.recipient, key);
    }

    [[gnu::always_inline]] inline void set_transient_storage(
        Context &ctx, bytes32_t const &key, bytes32_t const &value)
    {
        guest_set_transient_storage(*ctx.host, ctx.env.recipient, key, value);
    }

    [[gnu::always_inline]] inline TxContext const *
    get_tx_context(Host const &host)
    {
        return guest_get_tx_context(host);
    }

    [[gnu::always_inline]] inline uint256_t
    get_balance(Context const &ctx, Address const &address)
    {
        return guest_get_balance(*ctx.host, address);
    }

    [[gnu::always_inline]] inline size_t
    get_code_size(Context const &ctx, Address const &address)
    {
        return guest_get_code_size(*ctx.host, address);
    }

    [[gnu::always_inline]] inline void emit_log(
        Context &ctx, uint8_t const *const data, size_t const data_size,
        bytes32_t const topics[], size_t const num_topics)
    {
        guest_emit_log(
            *ctx.host, ctx.env.recipient, data, data_size, topics, num_topics);
    }
}
#endif
