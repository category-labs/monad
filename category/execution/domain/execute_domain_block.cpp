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
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/int.hpp>
#include <category/core/monad_exception.hpp>
#include <category/core/result.hpp>
#include <category/execution/domain/ale/application_encryption_context.hpp>
#include <category/execution/domain/chain_id.hpp>
#include <category/execution/domain/config.hpp>
#include <category/execution/domain/derive_domain_block.hpp>
#include <category/execution/domain/execute_domain_block.hpp>
#include <category/execution/domain/spoke.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/block_hash_history.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/genesis_state.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/process_requests.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>

#include <ankerl/unordered_dense.h>

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <variant>
#include <vector>

MONAD_DOMAIN_NAMESPACE_BEGIN

DomainChain::DomainChain(
    MonadChain const &l1_chain, uint64_t const domain_chain_id)
    : l1_chain_{l1_chain}
    , domain_chain_id_{domain_chain_id}
{
    MONAD_ASSERT_THROW(
        (domain_chain_id & NETWORK_CHAIN_ID_MASK) == l1_chain.get_chain_id(),
        "the private domain is not a domain of the L1 chain");
}

uint256_t DomainChain::get_chain_id() const
{
    return domain_chain_id_;
}

monad_revision DomainChain::get_monad_revision(uint64_t const timestamp) const
{
    return l1_chain_.get_monad_revision(timestamp);
}

GenesisState DomainChain::get_genesis_state() const
{
    return GenesisState{};
}

template <Traits traits>
    requires is_monad_trait_v<traits>
ChainContext<traits> domain_chain_context(
    ankerl::unordered_dense::segmented_set<Address> const
        &senders_and_authorities,
    std::vector<Address> const &senders,
    std::vector<std::vector<std::optional<Address>>> const &authorities,
    ExecutionMode const &mode,
    ApplicationEncryptionContext const *const encryption_context)
{
    // Reserve balance checks, the only users of the earlier blocks' sender
    // sets, are off in a private domain.
    static ankerl::unordered_dense::segmented_set<Address> const none;
    return ChainContext<traits>{
        .grandparent_senders_and_authorities = none,
        .parent_senders_and_authorities = none,
        .senders_and_authorities = senders_and_authorities,
        .senders = senders,
        .authorities = authorities,
        .private_domain = true,
        .domain_spoke = DOMAIN_SPOKE,
        .encryption_context = encryption_context,
        .mode = mode};
}

EXPLICIT_MONAD_TRAITS(domain_chain_context);

template <Traits traits>
    requires is_monad_trait_v<traits>
BlockHeader domain_execution_inputs(
    DerivedDomainBlock const &block, bytes32_t const &parent_hash)
{
    BlockHeader header{
        .parent_hash = parent_hash,
        .prev_randao = block.prev_randao,
        .number = block.number,
        .gas_limit = DOMAIN_BLOCK_GAS_LIMIT,
        .timestamp = block.timestamp,
        .extra_data = byte_string(32, 0),
        .beneficiary = Address{},
        .base_fee_per_gas = DOMAIN_GAS_PRICE};
    // Fork fields are present iff the revision has them, with the values of a
    // block without blobs, withdrawals or requests.
    if constexpr (traits::eip_4895_active()) {
        header.withdrawals_root = NULL_ROOT;
    }
    if constexpr (traits::eip_4844_header_active()) {
        header.blob_gas_used = 0;
        header.excess_blob_gas = 0;
    }
    if constexpr (traits::eip_4788_active()) {
        header.parent_beacon_block_root = bytes32_t{};
    }
    if constexpr (traits::eip_7685_header_active()) {
        header.requests_hash = compute_requests_hash({});
    }
    if constexpr (traits::eip_7843_active()) {
        header.block_access_list_hash = bytes32_t{};
        // Copied from the L1 block, whose header always has it at this
        // revision.
        MONAD_ASSERT(block.slot_number.has_value());
        header.slot_number = block.slot_number;
    }
    return header;
}

EXPLICIT_MONAD_TRAITS(domain_execution_inputs);

template <Traits traits>
    requires is_monad_trait_v<traits>
void execute_domain_block_header(
    BlockState &block_state, BlockHeader const &header)
{
    // No private domain runs an earlier revision. Some of those would not
    // store the parent's hash in state: see set_block_hash_history.
    MONAD_ASSERT(
        traits::monad_rev() >= MONAD_TEN,
        "private domains are not supported before MONAD_TEN");

    State state{block_state, Incarnation{header.number, 0}};
    deploy_block_hash_history_contract<traits>(state);
    set_block_hash_history<traits>(state, header);
    MONAD_ASSERT(block_state.can_merge(state));
    block_state.merge(state);
}

EXPLICIT_MONAD_TRAITS(execute_domain_block_header);

template <Traits traits>
    requires is_monad_trait_v<traits>
Result<std::vector<Receipt>> execute_domain_block(
    DomainChain const &chain, DerivedDomainBlock const &derived,
    BlockHeader const &header, BlockState &block_state,
    BlockHashBuffer const &block_hashes, fiber::PriorityPool &priority_pool,
    ApplicationEncryptionContext const *const encryption_context)
{
    MONAD_ASSERT(
        encryption_context == nullptr ||
        chain.get_chain_id() == encryption_context->domain_chain_id);
    auto const &transactions = derived.transactions;
    MONAD_ASSERT(derived.senders.size() == transactions.size());

    execute_domain_block_header<traits>(block_state, header);

    auto const authorities = recover_authorities(transactions, priority_pool);
    auto const senders_and_authorities =
        combine_senders_and_authorities(derived.senders, authorities);
    auto const chain_ctx = domain_chain_context<traits>(
        senders_and_authorities,
        derived.senders,
        authorities,
        {},
        encryption_context);

    std::vector<std::unique_ptr<CallTracerBase>> call_tracers{
        transactions.size()};
    std::vector<std::unique_ptr<trace::StateTracer>> state_tracers{
        transactions.size()};
    for (size_t i = 0; i < transactions.size(); ++i) {
        call_tracers[i] = std::make_unique<NoopCallTracer>();
        state_tracers[i] =
            std::make_unique<trace::StateTracer>(std::monostate{});
    }
    BlockMetrics block_metrics;
    return execute_block_transactions<traits>(
        chain,
        header,
        transactions,
        derived.senders,
        authorities,
        block_state,
        block_hashes,
        priority_pool.fiber_group(),
        block_metrics,
        call_tracers,
        state_tracers,
        chain_ctx,
        nullptr,
        false);
}

EXPLICIT_MONAD_TRAITS(execute_domain_block);

MONAD_DOMAIN_NAMESPACE_END
