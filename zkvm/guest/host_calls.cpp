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

// The guest_* host calls of zkvm/category/vm/runtime/host_calls.hpp. The
// witness always runs StateHost<traits>, so each call casts to it, unchecked,
// and calls it or its State directly.

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/host_calls.hpp>
#include <zkvm/state/sstore_status.hpp>

namespace monad::vm::runtime
{
    template <Traits traits>
    AccessStatus guest_sload_into(
        Host &host, Address const &address, bytes32_t const &key,
        bool const can_pay_cold_access, bytes32_t &value) noexcept
    {
        return static_cast<StateHostBase &>(host).state().sload_into<traits>(
            address, key, can_pay_cold_access, value);
    }

    EXPLICIT_TRAITS(guest_sload_into);

    template <Traits traits>
    SstoreStatus guest_sstore_into(
        Host &host, Address const &address, bytes32_t const &key,
        bytes32_t const &value, bool const can_pay_cold_access) noexcept
    {
        return static_cast<StateHostBase &>(host).state().sstore_into<traits>(
            address, key, value, can_pay_cold_access);
    }

    EXPLICIT_TRAITS(guest_sstore_into);
}
