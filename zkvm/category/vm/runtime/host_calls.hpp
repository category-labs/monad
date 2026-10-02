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
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/types.hpp>

#include <cstdint>

// Guest shadow of category/vm/runtime/host_calls.hpp. The witness always runs
// StateHost<traits>: the guest_* functions, defined next to it in
// zkvm/guest/host_calls.cpp, call it without virtual dispatch, so the compiler
// can inline its methods.

namespace monad::vm::runtime
{
    // An SSTORE's previous access status and storage status.
    struct SstoreStatus
    {
        AccessStatus access;
        StorageStatus storage;
    };

    // Warm the slot and return its previous access status. Read the slot into
    // value only if it was warm or can_pay_cold_access is true.
    template <Traits traits>
    AccessStatus guest_sload_into(
        Host &, Address const &, bytes32_t const &key, bool can_pay_cold_access,
        bytes32_t &value) noexcept;

    // Warm the slot and return its previous access status. Write value only if
    // the slot was warm or can_pay_cold_access is true.
    template <Traits traits>
    SstoreStatus guest_sstore_into(
        Host &, Address const &, bytes32_t const &key, bytes32_t const &value,
        bool can_pay_cold_access) noexcept;
}

namespace monad::vm::runtime::host_calls
{
    template <Traits traits>
    [[gnu::always_inline]] inline void
    load_storage(Context &ctx, bytes32_t const &key, uint256_t &result)
    {
        // Skip the read if cold-access gas is insufficient; deduct_gas then
        // exits before the uninitialized value can be used.
        bytes32_t value;
        if (guest_sload_into<traits>(
                *ctx.host,
                ctx.env.recipient,
                key,
                ctx.gas_remaining >= traits::cold_storage_cost(),
                value) == AccessStatus::Cold) {
            ctx.deduct_gas(traits::cold_storage_cost());
        }
        result = load_be<uint256_t>(value);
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
}
