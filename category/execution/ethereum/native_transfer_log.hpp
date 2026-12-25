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
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/vm/evm/traits.hpp>

MONAD_NAMESPACE_BEGIN

class State;

// Sender for the EIP-7002/EIP-7251 system calls; emitter for EIP-7708's logs.
inline constexpr Address ETH_SYSTEM_ADDRESS =
    0xfffffffffffffffffffffffffffffffffffffffe_address;

// An ERC-20 Transfer log.
Receipt::Log make_native_transfer_log(
    Address const &log_address, Address const &from, Address const &to,
    uint256_t const &value);

namespace detail
{
    void emit_native_transfer_log(
        State &, CallTracerBase &, Address const &from, Address const &to,
        uint256_t const &value);
}

template <Traits traits>
void report_native_transfer(
    State &state, CallTracerBase &call_tracer, Address const &from,
    Address const &to, uint256_t const &value)
{
    if (MONAD_LIKELY(value == 0)) {
        return;
    }

    call_tracer.on_native_transfer(from, to, value);

    if constexpr (traits::eip_7708_active()) {
        if (from != to) {
            detail::emit_native_transfer_log(
                state, call_tracer, from, to, value);
        }
    }
}

MONAD_NAMESPACE_END
