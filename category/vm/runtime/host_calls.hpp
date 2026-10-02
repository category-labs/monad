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

#include <category/core/bytes.hpp>
#include <category/core/int.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/types.hpp>

#include <cstdint>

// The runtime's calls into the execution host, through the vm::Host virtuals.
// The guest's shadow of this header, zkvm/category/vm/runtime/host_calls.hpp,
// calls its one concrete host directly.

namespace monad::vm::runtime::host_calls
{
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
}
