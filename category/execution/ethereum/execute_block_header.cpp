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

#include <category/core/address.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/block_hash_history.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/event/exec_event_ctypes.h>
#include <category/execution/ethereum/event/exec_event_recorder.hpp>
#include <category/execution/ethereum/event/record_txn_events.hpp>
#include <category/execution/ethereum/execute_block_header.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/page_cache/page_cache.hpp>
#include <category/execution/monad/staking/execute_block_prelude.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using namespace monad::literals;

// EIP-4788
void set_beacon_root(State &state, BlockHeader const &header)
{
    constexpr auto BEACON_ROOTS_ADDRESS{
        0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02_address};
    constexpr uint256_t HISTORY_BUFFER_LENGTH{8191};

    if (state.account_exists(BEACON_ROOTS_ADDRESS)) {
        uint256_t const timestamp{header.timestamp};
        bytes32_t const k1{
            store_be_as<bytes32_t>(timestamp % HISTORY_BUFFER_LENGTH)};
        bytes32_t const k2{store_be_as<bytes32_t>(
            timestamp % HISTORY_BUFFER_LENGTH + HISTORY_BUFFER_LENGTH)};
        state.set_storage(
            BEACON_ROOTS_ADDRESS, k1, store_be_as<bytes32_t>(timestamp));
        state.set_storage(
            BEACON_ROOTS_ADDRESS, k2, header.parent_beacon_block_root.value());
    }
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

template <Traits traits>
void execute_block_header(
    BlockState &block_state, BlockHeader const &header,
    ExecutionEventRecorder *exec_recorder)
{
    static_assert(traits::evm_rev() >= EvmRevision::TangerineWhistle);

    State state{block_state, Incarnation{header.number, 0}};

    deploy_block_hash_history_contract<traits>(state);
    set_block_hash_history<traits>(state, header);

    if constexpr (traits::eip_4788_active()) {
        set_beacon_root(state, header);
    }

    if constexpr (traits::page_cache_active()) {
        page_cache::create_table_account(state);
    }

    // TODO: move to execute_monad_block eventually
    if constexpr (is_monad_trait_v<traits>) {
        staking::execute_block_prelude<traits>(state);
    }

    MONAD_ASSERT_THROW(
        block_state.can_merge(state), "block state cannot be merged");
    block_state.merge(state);
    record_account_access_events(
        exec_recorder, MONAD_ACCT_ACCESS_BLOCK_PROLOGUE, state);
}

EXPLICIT_TRAITS(execute_block_header);

MONAD_NAMESPACE_END
