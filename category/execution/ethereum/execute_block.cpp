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
#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/bytes_hash_compare.hpp>
#include <category/core/config.hpp>
#include <category/core/fiber/fiber_group.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/monad_exception.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/block_reward.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/fmt/transaction_fmt.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/dispatch_transaction.hpp>
#include <category/execution/ethereum/event/exec_event_ctypes.h>
#include <category/execution/ethereum/event/exec_event_recorder.hpp>
#include <category/execution/ethereum/event/record_txn_events.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execute_block_header.hpp>
#include <category/execution/ethereum/execute_transaction.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/process_requests.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/event_trace.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/page_cache/page_cache.hpp>
#include <category/execution/monad/staking/priority_fee.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>

#include <ankerl/unordered_dense.h>
#include <boost/fiber/future/promise.hpp>
#include <boost/outcome/try.hpp>

#include <quill/std/Optional.h>

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using namespace monad::literals;

// EIP-4895
void process_withdrawal(
    State &state, std::optional<std::vector<Withdrawal>> const &withdrawals)
{
    if (withdrawals.has_value()) {
        for (auto const &withdrawal : withdrawals.value()) {
            state.add_to_balance(
                withdrawal.recipient, uint256_t{withdrawal.amount} * GWEI);
        }
    }
}

struct AddressKey
{
    static constexpr size_t k_bytes = sizeof(Address) + sizeof(bytes32_t);

    uint8_t bytes[k_bytes];

    AddressKey() = default;

    AddressKey(Address const &addr, bytes32_t const &key)
    {
        memcpy(bytes, addr.bytes, sizeof(Address));
        memcpy(&bytes[sizeof(Address)], key.bytes, sizeof(bytes32_t));
    }

    bool operator==(AddressKey const &other) const
    {
        return memcmp(bytes, other.bytes, k_bytes) == 0;
    }
};

void prefetch_access_lists(
    std::span<Transaction const> const transactions, BlockState &block_state,
    fiber::FiberGroup &priority_pool, BlockMetrics &block_metrics)
{
    auto const access_list_begin = std::chrono::steady_clock::now();
    ankerl::unordered_dense::map<Address, Incarnation> access_list_accounts;
    {
        for (Transaction const &tx : transactions) {
            for (auto const &ae : tx.access_list) {
                access_list_accounts.try_emplace(ae.a, Incarnation{0, 0});
            }
        }
        size_t const count = access_list_accounts.size();
        MONAD_ASSERT_THROW(
            count <= std::numeric_limits<std::ptrdiff_t>::max(),
            "access list prefetch count overflows ptrdiff_t");
        std::shared_ptr<boost::fibers::promise<void>[]> const promises{
            new boost::fibers::promise<void>[count]};
        size_t i = 0;
        for (auto const &[addr, _] : access_list_accounts) {
            MONAD_ASSERT(i < count);
            priority_pool.submit(i, [promises, i, addr, &block_state]() {
                std::exception_ptr current_exception = nullptr;
                try {
                    block_state.read_account(addr);
                }
                catch (...) {
                    current_exception = std::current_exception();
                }
                auto &promise = promises[static_cast<std::ptrdiff_t>(i)];
                if (MONAD_UNLIKELY(current_exception)) {
                    promise.set_exception(current_exception);
                }
                else {
                    promise.set_value();
                }
            });
            ++i;
        }
        block_metrics.num_access_list_addrs = count;
        std::exception_ptr first_exception = nullptr;
        for (size_t j = 0; j < count; ++j) {
            auto const e = promises[static_cast<std::ptrdiff_t>(j)]
                               .get_future()
                               .get_exception_ptr();
            if (e && !first_exception) {
                first_exception = e;
            }
        }
        if (MONAD_UNLIKELY(first_exception)) {
            std::rethrow_exception(first_exception);
        }
        MONAD_ASSERT_THROW(i == count, "access list account prefetch miscount");
        for (auto &[addr, incarnation] : access_list_accounts) {
            auto const account = block_state.read_account(addr);
            incarnation = account ? account->incarnation : Incarnation{0, 0};
        }
    }
    {
        using AddressKeyHash = BytesHashCompare<AddressKey>;
        ankerl::unordered_dense::
            map<AddressKey, std::pair<Address, bytes32_t>, AddressKeyHash>
                storage_keys;
        for (Transaction const &tx : transactions) {
            for (auto const &ae : tx.access_list) {
                for (bytes32_t const &key : ae.keys) {
                    storage_keys.try_emplace(
                        AddressKey{ae.a, key}, std::make_pair(ae.a, key));
                }
            }
        }
        size_t const count = storage_keys.size();
        MONAD_ASSERT_THROW(
            count <= std::numeric_limits<std::ptrdiff_t>::max(),
            "access list prefetch count overflows ptrdiff_t");
        std::shared_ptr<boost::fibers::promise<void>[]> const promises{
            new boost::fibers::promise<void>[count]};
        size_t i = 0;
        for (auto const &[_, addr_key] : storage_keys) {
            auto const &[addr, key] = addr_key;
            auto const it = access_list_accounts.find(addr);
            MONAD_ASSERT(it != access_list_accounts.end());
            Incarnation const incarnation = it->second;
            MONAD_ASSERT(i < count);
            priority_pool.submit(
                i, [promises, i, addr, incarnation, key, &block_state]() {
                    std::exception_ptr current_exception = nullptr;
                    try {
                        block_state.read_storage(addr, incarnation, key);
                    }
                    catch (...) {
                        current_exception = std::current_exception();
                    }
                    auto &promise = promises[static_cast<std::ptrdiff_t>(i)];
                    if (MONAD_UNLIKELY(current_exception)) {
                        promise.set_exception(current_exception);
                    }
                    else {
                        promise.set_value();
                    }
                });
            ++i;
        }
        block_metrics.num_access_list_keys = count;
        std::exception_ptr first_exception = nullptr;
        for (size_t j = 0; j < count; ++j) {
            auto const e = promises[static_cast<std::ptrdiff_t>(j)]
                               .get_future()
                               .get_exception_ptr();
            if (e && !first_exception) {
                first_exception = e;
            }
        }
        if (MONAD_UNLIKELY(first_exception)) {
            std::rethrow_exception(first_exception);
        }
        MONAD_ASSERT_THROW(i == count, "access list storage prefetch miscount");
    }
    block_metrics.access_list_time =
        std::chrono::duration_cast<std::chrono::microseconds>(
            std::chrono::steady_clock::now() - access_list_begin);
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

std::vector<std::optional<Address>> recover_senders(
    std::span<Transaction const> const transactions,
    fiber::PriorityPool &priority_pool)
{
    std::vector<std::optional<Address>> senders{transactions.size()};

    std::shared_ptr<boost::fibers::promise<void>[]> const promises{
        new boost::fibers::promise<void>[transactions.size()]};

    for (unsigned i = 0; i < transactions.size(); ++i) {
        priority_pool.submit(
            i,
            [i = i,
             promises = promises,
             &sender = senders[i],
             &transaction = transactions[i]] {
                sender = recover_sender(transaction);
                promises[i].set_value();
            });
    }

    for (unsigned i = 0; i < transactions.size(); ++i) {
        promises[i].get_future().wait();
    }

    return senders;
}

std::vector<std::vector<std::optional<Address>>> recover_authorities(
    std::span<Transaction const> const transactions,
    fiber::PriorityPool &priority_pool)
{
    std::vector<std::vector<std::optional<Address>>> authorities{
        transactions.size()};
    std::vector<std::shared_ptr<boost::fibers::promise<void>[]>> promises{
        transactions.size()};

    for (auto i = 0u; i < transactions.size(); ++i) {
        authorities[i] = std::vector<std::optional<Address>>{
            transactions[i].authorization_list.size()};
        promises[i] = std::shared_ptr<boost::fibers::promise<void>[]>{
            new boost::fibers::promise<void>[authorities[i].size()]};

        for (auto j = 0u; j < authorities[i].size(); ++j) {
            priority_pool.submit(
                i,
                [j = j,
                 auth_promises = promises[i],
                 &auth = authorities[i][j],
                 &auth_entry = transactions[i].authorization_list[j]]() {
                    auth = recover_authority(auth_entry);
                    auth_promises[j].set_value();
                });
        }
    }

    for (auto i = 0u; i < transactions.size(); ++i) {
        for (auto j = 0u; j < transactions[i].authorization_list.size(); ++j) {
            promises[i][j].get_future().wait();
        }
    }

    return authorities;
}

template <Traits traits>
Result<std::vector<Receipt>> execute_block_transactions(
    Chain const &chain, BlockHeader const &header,
    std::span<Transaction const> const transactions,
    std::span<Address const> const senders,
    std::span<std::vector<std::optional<Address>> const> const authorities,
    BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
    fiber::FiberGroup &priority_pool, BlockMetrics &block_metrics,
    std::span<std::unique_ptr<CallTracerBase>> const call_tracers,
    std::span<std::unique_ptr<trace::StateTracer>> const state_tracers,
    ChainContext<traits> const &chain_ctx,
    ExecutionEventRecorder *const exec_recorder, bool const trace_transfers)
{
    MONAD_ASSERT(senders.size() == transactions.size());
    MONAD_ASSERT(senders.size() == call_tracers.size());
    MONAD_ASSERT(senders.size() == state_tracers.size());

    std::shared_ptr<boost::fibers::promise<void>[]> const promises{
        new boost::fibers::promise<void>[transactions.size() + 1]};
    std::shared_ptr<boost::fibers::future<void>[]> const futures{
        new boost::fibers::future<void>[transactions.size() + 1]};
    for (auto i = 0u; i < transactions.size() + 1; ++i) {
        futures[i] = promises[i].get_future();
    }
    promises[0].set_value();

    std::shared_ptr<std::optional<Result<Receipt>>[]> const results{
        new std::optional<Result<Receipt>>[transactions.size()]};
    size_t const txn_count = transactions.size();

    auto const tx_exec_begin = std::chrono::steady_clock::now();
    for (unsigned i = 0; i < txn_count; ++i) {
        priority_pool.submit(
            i,
            [&chain = chain,
             i = i,
             results = results,
             promises = promises,
             futures = futures,
             &transaction = transactions[i],
             &sender = senders[i],
             &authorities = authorities[i],
             &header = header,
             &block_hash_buffer = block_hash_buffer,
             &block_state,
             &block_metrics,
             &call_tracer = *call_tracers[i],
             &state_tracer = *state_tracers[i],
             &chain_ctx = chain_ctx,
             exec_recorder = exec_recorder,
             trace_transfers = trace_transfers] {
                record_txn_marker_event(
                    exec_recorder, MONAD_EXEC_TXN_PERF_EVM_ENTER, i);
                std::exception_ptr current_exception = nullptr;
                try {
                    results[i] = dispatch_transaction<traits>(
                        chain,
                        i,
                        transaction,
                        sender,
                        authorities,
                        header,
                        block_hash_buffer,
                        block_state,
                        block_metrics,
                        futures[i],
                        call_tracer,
                        state_tracer,
                        chain_ctx,
                        exec_recorder,
                        trace_transfers);
                    if (results[i]->has_error()) {
                        record_txn_error_event(
                            exec_recorder, i, results[i]->error());
                    }
                    record_txn_marker_event(
                        exec_recorder, MONAD_EXEC_TXN_PERF_EVM_EXIT, i);
                }
                catch (...) {
                    current_exception = std::current_exception();
                }

                // Call `promises[i + 1].set_{exception,value}` as the last
                // thing, signalling that this transaction has finished.
                if (MONAD_UNLIKELY(current_exception)) {
                    // An exception occurred during the execution of this
                    // transaction. We must wait on the predecessor transaction
                    // here to maintain the invariant that execution of every
                    // transaction has finished before processing the results.
                    // We wait here rather than inside the catch block, because
                    // Boost Fiber does not support suspending within an
                    // exception handler.
                    futures[i].wait();
                    promises[i + 1].set_exception(current_exception);
                }
                else {
                    promises[i + 1].set_value();
                }
            });
    }

    auto const last = static_cast<ptrdiff_t>(transactions.size());
    futures[last].wait();
    for (ptrdiff_t i = 1; i <= last; ++i) {
        futures[i].get();
    }
    block_metrics.tx_exec_time =
        std::chrono::duration_cast<std::chrono::microseconds>(
            std::chrono::steady_clock::now() - tx_exec_begin);

    std::vector<Receipt> retvals;
    for (unsigned i = 0; i < transactions.size(); ++i) {
        MONAD_ASSERT_THROW(
            results[i].has_value(), "missing transaction result");
        auto &result = results[i].value();
        if (MONAD_UNLIKELY(result.has_error())) {
            LOG_ERROR(
                "tx {} {} validation failed: {}",
                i,
                transactions[i],
                result.assume_error().message().c_str());
            return std::move(result).as_failure();
        }
        retvals.push_back(std::move(result).assume_value());
    }

    // YP eq. 22
    uint64_t cumulative_gas_used = 0;
    for (auto &receipt : retvals) {
        cumulative_gas_used += receipt.gas_used;
        receipt.gas_used = cumulative_gas_used;
    }

    return retvals;
}

template <Traits traits>
Result<std::vector<Receipt>> execute_block(
    Chain const &chain, Block const &block,
    std::span<Address const> const senders,
    std::span<std::vector<std::optional<Address>> const> const authorities,
    BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
    fiber::FiberGroup &priority_pool, BlockMetrics &block_metrics,
    std::span<std::unique_ptr<CallTracerBase>> const call_tracers,
    std::span<std::unique_ptr<trace::StateTracer>> const state_tracers,
    trace::StateTracer &system_call_state_tracer,
    ChainContext<traits> const &chain_ctx,
    ExecutionEventRecorder *const exec_recorder, bool const trace_transfers,
    std::optional<bytes32_t> *const requests_hash_out)
{
    static_assert(traits::evm_rev() >= EvmRevision::SpuriousDragon);

    TRACE_BLOCK_EVENT(StartBlock);

    MONAD_ASSERT(senders.size() == block.transactions.size());
    MONAD_ASSERT(senders.size() == call_tracers.size());
    MONAD_ASSERT(senders.size() == state_tracers.size());

    execute_block_header<traits>(block_state, block.header, exec_recorder);

    if (access_list_prefetch(chain_ctx.mode)) {
        prefetch_access_lists(
            block.transactions, block_state, priority_pool, block_metrics);
    }

    BOOST_OUTCOME_TRY(
        auto const retvals,
        execute_block_transactions<traits>(
            chain,
            block.header,
            block.transactions,
            senders,
            authorities,
            block_state,
            block_hash_buffer,
            priority_pool,
            block_metrics,
            call_tracers,
            state_tracers,
            chain_ctx,
            exec_recorder,
            trace_transfers));

    State state{
        block_state, Incarnation{block.header.number, Incarnation::LAST_TX}};

    if constexpr (traits::eip_4895_active()) {
        process_withdrawal(state, block.withdrawals);
    }

    if constexpr (traits::eip_7685_active()) {
        MONAD_ASSERT_THROW(
            block.header.requests_hash.has_value(),
            "block header must have requests hash when EIP-7685 is active");
        BOOST_OUTCOME_TRY(
            auto const computed_requests_hash,
            process_requests<traits>(
                chain,
                state,
                block_hash_buffer,
                block.header,
                system_call_state_tracer,
                chain_ctx,
                retvals));
        if (MONAD_UNLIKELY(
                !skip_requests_hash_validation(chain_ctx.mode) &&
                computed_requests_hash != block.header.requests_hash.value())) {
            return BlockError::InvalidRequestsHash;
        }
        if (requests_hash_out != nullptr) {
            *requests_hash_out = computed_requests_hash;
        }
    }

    if constexpr (traits::eip_7928_active()) {
        MONAD_ASSERT_THROW(
            block.header.block_access_list_hash.has_value(),
            "block header must have block access list hash when EIP-7928 is "
            "active");
        // TODO(EIP-7928) compute and validate hash
    }

    apply_block_reward<traits>(state, block);

    // TODO: move to execute_monad_block
    if constexpr (traits::mip_11_active()) {
        staking::distribute_priority_fees(state);
    }

    if constexpr (traits::page_cache_active()) {
        page_cache::apply_block_draws(
            state,
            block.header.number,
            block_state.page_cache_seed(),
            block_state.take_page_draws());
    }

    state.destruct_touched_dead();

    MONAD_ASSERT_THROW(
        block_state.can_merge(state), "block state cannot be merged");
    block_state.merge(state);
    record_account_access_events(
        exec_recorder, MONAD_ACCT_ACCESS_BLOCK_EPILOGUE, state);

    return retvals;
}

// Explicit instantiations using EXPLICIT_TRAITS macro
EXPLICIT_TRAITS(execute_block_transactions);
EXPLICIT_TRAITS(execute_block);

MONAD_NAMESPACE_END
