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
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/host_calls.hpp>
#include <zkvm/state/sstore_status.hpp>

#include <cstddef>
#include <cstdint>
#include <optional>

namespace monad::vm::runtime
{
    template <Traits traits>
    AccessStatus guest_sload_into(
        Host &host, Address const &address, bytes32_t const &key,
        bool const can_pay_cold_access, uint256_t &value) noexcept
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

    template <Traits traits>
    AccessStatus
    guest_access_account(Host &host, Address const &address) noexcept
    {
        return static_cast<StateHost<traits> &>(host).access_account(address);
    }

    EXPLICIT_TRAITS(guest_access_account);

    template <Traits traits>
    vm::Result guest_call(Host &host, Message const &message) noexcept
    {
        return static_cast<StateHost<traits> &>(host).call(message);
    }

    EXPLICIT_TRAITS(guest_call);

    bytes32_t guest_get_transient_storage(
        Host const &host, Address const &address, bytes32_t const &key) noexcept
    {
        return static_cast<StateHostBase const &>(host)
            .StateHostBase::get_transient_storage(address, key);
    }

    void guest_set_transient_storage(
        Host &host, Address const &address, bytes32_t const &key,
        bytes32_t const &value) noexcept
    {
        static_cast<StateHostBase &>(host).StateHostBase::set_transient_storage(
            address, key, value);
    }

    TxContext const *guest_get_tx_context(Host const &host) noexcept
    {
        return static_cast<StateHostBase const &>(host)
            .StateHostBase::get_tx_context();
    }

    size_t
    guest_get_code_size(Host const &host, Address const &address) noexcept
    {
        return static_cast<StateHostBase const &>(host)
            .StateHostBase::get_code_size(address);
    }

    uint256_t
    guest_get_balance(Host const &host, Address const &address) noexcept
    {
        return static_cast<StateHostBase const &>(host)
            .StateHostBase::get_balance(address);
    }

    void guest_emit_log(
        Host &host, Address const &address, uint8_t const *const data,
        size_t const data_size, bytes32_t const topics[],
        size_t const num_topics) noexcept
    {
        static_cast<StateHostBase &>(host).StateHostBase::emit_log(
            address, data, data_size, topics, num_topics);
    }

    std::optional<Address>
    guest_delegate_of(Host const &host, Address const &address) noexcept
    {
        auto const &state_host = static_cast<StateHostBase const &>(host);
        // A code tracer must see the read: take the host's copying path.
        if (MONAD_UNLIKELY(trace::is_code_tracer(state_host.state_tracer_))) {
            return state_host.resolve_delegation(address);
        }
        return state_host.state().delegate_of(address);
    }
}
