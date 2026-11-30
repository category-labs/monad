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

// AWS-LC's libcrypto symbols are prefixed; rename before any OpenSSL headers.
#pragma redefine_extname RAND_bytes AWS_RAND_bytes

#include <category/rpc/monad_executor.h>
#include <category/rpc/overrides.hpp>

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/fiber/fiber_group.hpp>
#include <category/core/fiber/fiber_thread_pool.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/likely.h>
#include <category/core/log.hpp>
#include <category/core/monad_exception.hpp>
#include <category/core/result.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/core/seeded_fast_hash.hpp>
#include <category/execution/domain/execute_domain_block.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/chain_config.h>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/receipt_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/rlp/withdrawal_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/db/ordered_trie.hpp>
#include <category/execution/ethereum/db/trie_rodb.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/event/exec_event_ctypes.h>
#include <category/execution/ethereum/event/exec_event_recorder.hpp>
#include <category/execution/ethereum/event/record_block_events.hpp>
#include <category/execution/ethereum/event/record_consensus_events.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execute_block_header.hpp>
#include <category/execution/ethereum/execute_transaction.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/rlp/call_frame_rlp.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/trace/tracer_config.h>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/execution/ethereum/validate_transaction.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/execution/monad/chain/chain_factory.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/reserve_balance.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/rpc/chain_context_buffer.hpp>
#include <category/rpc/eth_simulate_block_hash_buffer.hpp>
#include <category/rpc/lazy_block_hash.hpp>
#include <category/rpc/null_db.hpp>
#include <category/rpc/simulate_chain.hpp>
#include <category/rpc/simulation_error.hpp>
#include <category/rpc/utils/response_size.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/switch_traits.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>

#include <boost/fiber/future/promise.hpp>
#include <boost/outcome/try.hpp>
#include <boost/scope_exit.hpp>

#include <openssl/rand.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <format>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

#include <string.h>

#include <ankerl/unordered_dense.h>
#include <nlohmann/json.hpp>

using namespace monad;

namespace
{
    char const *const UNEXPECTED_EXCEPTION_ERR_MSG = "unexpected error";
    char const *const EXCEED_QUEUE_SIZE_ERR_MSG =
        "failure to submit eth_call to thread pool: queue size exceeded";
    char const *const ETH_SIMULATE_EXCEED_QUEUE_SIZE_ERR_MSG =
        "failure to submit eth_simulateV1 to thread pool: queue size exceeded";
    char const *const TIMEOUT_ERR_MSG =
        "failure to execute eth_call: queuing time exceeded timeout threshold";
    char const *const PRESTATE_TRACER_SUPPORT_ERR_MSG =
        "only the prestate tracer and the statediff "
        "tracer are supported";
    char const *const CANNOT_TRACE_GENESIS_ERR_MSG =
        "cannot trace genesis block";
    char const *const CANNOT_TRACE_WITHOUT_DB_ERR_MSG =
        "cannot trace without a database";
    char const *const RECOVER_SENDER_ERR_MSG = "failed to recover sender";
    char const *const TRANSACTIONS_CONTEXT_ERR_MSG =
        "failed to recover the transactions context";
    char const *const PARENT_TRANSACTIONS_CONTEXT_ERR_MSG =
        "failed to recover the parent transactions context";
    char const *const GRANDPARENT_TRANSACTIONS_CONTEXT_ERR_MSG =
        "failed to recover the grandparent transactions context";
    char const *const TRANSACTION_OUT_OF_BOUNDS_ERR_MSG =
        "transaction out of bounds";
    char const *const PRIVATE_DOMAIN_L1_ERR_MSG =
        "a private domain needs a Monad chain configuration";
    char const *const PRIVATE_DOMAIN_UNSUPPORTED_ERR_MSG =
        "not supported on a private domain";
    namespace eth_simulate_json = monad::rpc::eth_simulateV1::json_fields;
    static ankerl::unordered_dense::segmented_set<Address>
        empty_senders_and_authorities{};

    // The chain a request executes on: the L1 that `chain_config` names, or
    // the private domain `domain_chain_id` of it.
    class RequestChain
    {
        std::unique_ptr<Chain> l1_;
        std::optional<domain::DomainChain> domain_;

    public:
        RequestChain(
            monad_chain_config const chain_config,
            std::optional<uint64_t> const domain_chain_id)
            : l1_{make_chain(chain_config)}
        {
            if (domain_chain_id.has_value()) {
                auto const *const l1 =
                    dynamic_cast<MonadChain const *>(l1_.get());
                MONAD_ASSERT_THROW(l1 != nullptr, PRIVATE_DOMAIN_L1_ERR_MSG);
                domain_.emplace(*l1, *domain_chain_id);
            }
        }

        Chain const *get() const
        {
            return domain_.has_value() ? &*domain_ : l1_.get();
        }

        Chain const &operator*() const
        {
            return *get();
        }

        Chain const *operator->() const
        {
            return get();
        }
    };

    class StateDb
    {
        std::variant<NullDb, TrieRODb> db_;

    public:
        explicit StateDb(mpt::Db *const db)
        {
            if (db != nullptr) {
                db_.emplace<TrieRODb>(*db);
            }
        }

        Db &get()
        {
            return std::visit([](Db &db) -> Db & { return db; }, db_);
        }
    };

    void apply_state_overrides(
        BlockState &block_state, Incarnation const incarnation,
        monad_state_override const &state_overrides)
    {
        State state{block_state, incarnation};

        for (auto const &[address, state_delta] :
             state_overrides.override_sets) {
            // This would avoid seg-fault on storage override for
            // non-existing accounts
            if (MONAD_UNLIKELY(!state.account_exists(address))) {
                state.create_contract(address);
            }

            if (state_delta.balance.has_value()) {
                uint256_t const new_balance = state_delta.balance.value();
                uint256_t const current_balance = state.get_balance(address);
                if (new_balance > current_balance) {
                    state.add_to_balance(
                        address, new_balance - current_balance);
                }
                else {
                    state.subtract_from_balance(
                        address, current_balance - new_balance);
                }
            }

            if (state_delta.nonce.has_value()) {
                state.set_nonce(address, state_delta.nonce.value());
            }

            if (state_delta.code.has_value()) {
                state.set_code(address, state_delta.code.value());
            }

            auto const update_state =
                [&address = address, &state = state](
                    ankerl::unordered_dense::
                        segmented_map<bytes32_t, bytes32_t> const &diff) {
                    for (auto const &[key, value] : diff) {
                        state.set_storage(address, key, value);
                    }
                };

            // Remove single storage
            if (!state_delta.state_diff.empty()) {
                // we need to access the account first before accessing its
                // storage
                (void)state.get_nonce(address);
                update_state(state_delta.state_diff);
            }

            // Remove all override
            if (auto const &state_object = state_delta.state;
                state_object.has_value()) {
                state.set_to_state_incarnation(address);
                update_state(*state_object);
            }
        }
        MONAD_ASSERT_THROW(
            block_state.can_merge(state), "failed to apply state override");
        block_state.merge(state);
    }

    template <Traits traits>
    Result<vm::Result> eth_call_impl(
        Chain const &chain, Transaction const &txn, BlockHeader const &header,
        uint64_t const block_number, bytes32_t const &block_id,
        Address const &sender, Db &db, vm::VM &vm,
        BlockHashBuffer const &buffer,
        monad_state_override const &state_overrides,
        CallTracerBase &call_tracer, trace::StateTracer &state_tracer,
        Simulation const &execution_mode)
    {
        BOOST_OUTCOME_TRY(static_validate_transaction<traits>(
            txn,
            header.base_fee_per_gas,
            header.excess_blob_gas,
            chain.get_chain_id(),
            chain.get_blob_schedule(header.timestamp),
            execution_mode));

        // Recover the authorities only after static validation, which bounds
        // the length of the authorization list by the gas limit.
        std::vector<std::optional<Address>> authorities;
        authorities.reserve(txn.authorization_list.size());
        for (auto const &auth : txn.authorization_list) {
            authorities.emplace_back(recover_authority(auth));
        }
        trace::exclude_authorities(state_tracer, authorities);

        db.set_block_and_prefix(block_number, block_id);
        BlockState block_state{db, vm};
        // avoid conflict with block reward txn
        Incarnation const incarnation{block_number, Incarnation::LAST_TX - 1u};
        apply_state_overrides(block_state, incarnation, state_overrides);

        State state{block_state, incarnation};

        auto const senders = std::vector{sender};
        auto const authorities_vec =
            std::vector<std::vector<std::optional<Address>>>{{authorities}};
        auto const senders_and_authorities =
            combine_senders_and_authorities(senders, authorities_vec);

        // Note that the chain context constructed for a simulated transaction
        // does not consider the parent and grandparent blocks. This means that
        // every transaction simulated will be allowed to empty an undelegated
        // sender's balance.
        auto const chain_context = [&] {
            if constexpr (is_monad_trait_v<traits>) {
                return ChainContext<traits>{
                    .grandparent_senders_and_authorities =
                        empty_senders_and_authorities,
                    .parent_senders_and_authorities =
                        empty_senders_and_authorities,
                    .senders_and_authorities = senders_and_authorities,
                    .senders = senders,
                    .authorities = authorities_vec,
                    .mode = execution_mode,
                };
            }
            else {
                return ChainContext<traits>{};
            }
        }();

        {
            State state{block_state, incarnation};
            if (execution_mode.private_domain()) {
                // A private domain's own validation: it charges nothing and
                // has no native token.
                BOOST_OUTCOME_TRY(validate_transaction<traits>(
                    txn,
                    sender,
                    state,
                    header.base_fee_per_gas.value_or(0),
                    authorities,
                    state_tracer,
                    chain_context));
            }
            else {
                BOOST_OUTCOME_TRY(validate_ethereum_transaction<traits>(
                    txn, sender, state, state_tracer, execution_mode));
            }
        }

        auto const tx_context = get_tx_context<traits>(
            txn,
            sender,
            header,
            chain.get_chain_id(),
            chain.get_blob_schedule(header.timestamp));

        StateHost<traits> host{
            call_tracer,
            state_tracer,
            tx_context,
            buffer,
            state,
            txn,
            header.base_fee_per_gas,
            0,
            chain_context};
        auto execution_result = ExecuteTransactionNoValidation<traits>{
            chain,
            txn,
            sender,
            authorities,
            header,
        }(state, host);

        // compute gas_refund and gas_used
        auto const gas_refund = compute_gas_refund<traits>(
            txn,
            static_cast<uint64_t>(execution_result.gas_left),
            static_cast<uint64_t>(execution_result.gas_refund));
        auto const gas_used = txn.gas_limit - gas_refund;
        call_tracer.on_finish(gas_used);

        execution_result.gas_refund = static_cast<int64_t>(gas_refund);

        trace::run_tracer<traits>(state_tracer, state);

        return execution_result;
    }

    std::pair<
        std::vector<Address>, std::vector<std::vector<std::optional<Address>>>>
    recover_senders_and_authorities(
        std::vector<Transaction> const &transactions)
    {
        std::vector<Address> senders;
        senders.reserve(transactions.size());
        for (auto const &txn : transactions) {
            auto const sender = recover_sender(txn);
            MONAD_ASSERT_THROW(sender.has_value(), RECOVER_SENDER_ERR_MSG);
            senders.emplace_back(sender.value());
        }

        std::vector<std::vector<std::optional<Address>>> authorities;
        authorities.reserve(transactions.size());
        for (auto const &txn : transactions) {
            std::vector<std::optional<Address>> txn_authorities;
            txn_authorities.reserve(txn.authorization_list.size());
            for (auto const &auth : txn.authorization_list) {
                txn_authorities.emplace_back(recover_authority(auth));
            }
            authorities.emplace_back(std::move(txn_authorities));
        }

        return {std::move(senders), authorities};
    }

    template <Traits traits>
    Result<nlohmann::json> eth_trace_block_or_transaction_impl(
        Chain const &chain,
        ankerl::unordered_dense::segmented_set<Address> const
            &grandparent_senders_and_authorities,
        ankerl::unordered_dense::segmented_set<Address> const
            &parent_senders_and_authorities,
        ankerl::unordered_dense::segmented_set<Address> const
            &senders_and_authorities,
        std::vector<Address> const &senders,
        std::vector<std::vector<std::optional<Address>>> const &authorities,
        BlockHeader const &header, std::vector<Transaction> const &transactions,
        bool const trace_transaction, uint64_t const transaction_index,
        BlockState &block_state, LazyBlockHash const &buffer,
        fiber::FiberGroup &tx_exec_pool, enum monad_tracer_config tracer_config,
        ChainKind const chain_kind)
    {
        MONAD_ASSERT_THROW(
            transactions.size() == senders.size(),
            "transactions and senders size mismatch");
        MONAD_ASSERT_THROW(
            transactions.size() == authorities.size(),
            "transactions and authorities size mismatch");

        size_t const transactions_size = [&]() {
            if (trace_transaction) {
                MONAD_ASSERT_THROW(
                    transaction_index <
                        static_cast<uint64_t>(transactions.size()),
                    TRANSACTION_OUT_OF_BOUNDS_ERR_MSG);
                return transaction_index + 1;
            }
            return transactions.size();
        }();

        std::span<Transaction const> const transactions_view{
            transactions.data(), transactions_size};
        std::span<Address const> const senders_view{
            senders.data(), transactions_size};
        std::span<std::vector<std::optional<Address>> const> const
            authorities_view{authorities.data(), transactions_size};

        // Execute block header
        if (chain_kind == ChainKind::PrivateDomain) {
            if constexpr (is_monad_trait_v<traits>) {
                domain::execute_domain_block_header<traits>(
                    block_state, header);
            }
        }
        else {
            execute_block_header<traits>(
                block_state, header, /*exec_recorder=*/nullptr);
        }
        BlockMetrics metrics{};

        std::vector<std::unique_ptr<trace::StateTracer>> state_tracers{};
        state_tracers.reserve(transactions_size);

        std::vector<std::unique_ptr<CallTracerBase>> noop_call_tracers{};
        noop_call_tracers.reserve(transactions_size);

        for (size_t i = 0; i < transactions_size; ++i) {
            noop_call_tracers.emplace_back(std::make_unique<NoopCallTracer>());
        }
        std::span<std::unique_ptr<CallTracerBase>> const noop_call_tracers_view{
            noop_call_tracers.data(), transactions_size};

        auto const chain_context = [&] {
            if constexpr (is_monad_trait_v<traits>) {
                return ChainContext<traits>{
                    .grandparent_senders_and_authorities =
                        grandparent_senders_and_authorities,
                    .parent_senders_and_authorities =
                        parent_senders_and_authorities,
                    .senders_and_authorities = senders_and_authorities,
                    .senders = senders,
                    .authorities = authorities,
                    .mode = LiveExecution{chain_kind},
                };
            }
            else {
                return ChainContext<traits>{};
            }
        }();

        // Trace single transaction
        if (trace_transaction) {
            // We allocate just one trace entry here as we only need to return
            // the trace result of `transactions[transaction_index]`.

            for (size_t i = 0; i < transactions_size - 1; ++i) {
                state_tracers.emplace_back(
                    std::make_unique<trace::StateTracer>(std::monostate{}));
            }

            nlohmann::json trace{};
            state_tracers.emplace_back(
                tracer_config == PRESTATE_TRACER
                    ? std::make_unique<trace::StateTracer>(
                          trace::PrestateTracer{trace, header.beneficiary})
                    : std::make_unique<trace::StateTracer>(
                          trace::StateDiffTracer{trace}));

            std::span<std::unique_ptr<trace::StateTracer>> const
                state_tracers_view{state_tracers.data(), transactions_size};

            BOOST_OUTCOME_TRY(execute_block_transactions<traits>(
                chain,
                header,
                transactions_view,
                senders_view,
                authorities_view,
                block_state,
                buffer,
                tx_exec_pool,
                metrics,
                noop_call_tracers_view,
                state_tracers_view,
                chain_context,
                /*exec_recorder=*/nullptr));
            return Result<nlohmann::json>{std::move(trace)};
        }
        else {
            // Helper to create a trace log entry of the form:
            //   {"result": { execution trace goes here }, "txHash": "0x..."}
            auto const trace_entry =
                [&transactions](
                    uint64_t const transaction_index) -> nlohmann::json {
                bytes32_t const tx_hash = to_bytes(keccak256(
                    rlp::encode_transaction(transactions[transaction_index])));
                nlohmann::json entry{
                    {"result", nlohmann::json{}},
                    {"txHash", std::format("0x{}", to_hex(tx_hash))}};
                return entry;
            };

            // Trace an entire block
            std::vector<nlohmann::json> traces{};
            traces.reserve(transactions_size);
            for (size_t i = 0; i < transactions_size; ++i) {
                traces.emplace_back(trace_entry(i));
                if (tracer_config == PRESTATE_TRACER) {
                    state_tracers.emplace_back(
                        std::make_unique<trace::StateTracer>(
                            trace::PrestateTracer{
                                traces[i]["result"], header.beneficiary}));
                }
                else {
                    state_tracers.emplace_back(
                        std::make_unique<trace::StateTracer>(
                            trace::StateDiffTracer{traces[i]["result"]}));
                }
            }

            std::span<std::unique_ptr<trace::StateTracer>> const
                state_tracers_view{state_tracers.data(), transactions_size};

            BOOST_OUTCOME_TRY(execute_block_transactions<traits>(
                chain,
                header,
                transactions_view,
                senders_view,
                authorities_view,
                block_state,
                buffer,
                tx_exec_pool,
                metrics,
                noop_call_tracers_view,
                state_tracers_view,
                chain_context,
                /*exec_recorder=*/nullptr));

            // Compose state traces
            return Result<nlohmann::json>{std::move(traces)};
        }
    }

    Result<void> eth_simulate_validate_inputs(
        size_t max_simulate_blocks, uint64_t default_timestamp_increment,
        std::vector<std::vector<Transaction>> const &calls,
        struct monad_block_override_vec const &block_overrides,
        struct monad_state_override_vec const &state_overrides,
        BlockHeader const &base_header, bool const instance_is_monad)
    {
        if (MONAD_UNLIKELY(
                calls.empty() || calls.size() > max_simulate_blocks ||
                block_overrides.overrides == nullptr ||
                state_overrides.overrides == nullptr)) {
            return SimulationError::InvalidInput;
        }
        if (instance_is_monad &&
            block_overrides.overrides->withdrawals.has_value()) {
            if (MONAD_UNLIKELY(
                    !block_overrides.overrides->withdrawals->empty())) {
                return SimulationError::WithdrawalsNotSupported;
            }
        }

        BlockHeader header = base_header;
        for (size_t i = 0; i < block_overrides.size; ++i) {
            auto const &bo = block_overrides.overrides[i];
            // From the specification
            // (https://geth.ethereum.org/docs/interacting-with-geth/rpc/ns-eth):
            // > When overriding multiple blocks, block numbers must
            // > increment. Skipping numbers is allowed and skipped
            // > blocks are included in the response.
            uint64_t const block_number = bo.number.value_or(header.number + 1);
            if (MONAD_UNLIKELY(block_number <= header.number)) {
                return SimulationError::BlockNumbersNotIncreasing;
            }
            if (MONAD_UNLIKELY(
                    block_number - base_header.number > max_simulate_blocks)) {
                return SimulationError::InvalidInput;
            }
            uint64_t const gap = block_number - header.number;
            // Possible block number override has been validated; we can
            // partially update our loop carried header.
            header.number = block_number;

            // > Time must either increase or remain constant
            // > relative to the previous block. If time is not
            // > specified, it's incremented by one for each block.

            // Each of the gap - 1 skipped numbers gets a synthetic block.
            uint64_t const steps = bo.time.has_value() ? gap - 1 : gap;
            uint64_t advance;
            if (MONAD_UNLIKELY(
                    __builtin_mul_overflow(
                        steps, default_timestamp_increment, &advance) ||
                    __builtin_add_overflow(
                        header.timestamp, advance, &header.timestamp))) {
                return SimulationError::BlockTimestampsNotMonotonic;
            }
            if (bo.time.has_value()) {
                if (MONAD_UNLIKELY(header.timestamp > *bo.time)) {
                    return SimulationError::BlockTimestampsNotMonotonic;
                }
                header.timestamp = *bo.time;
            }
        }
        if (MONAD_UNLIKELY(header.number <= base_header.number)) {
            return SimulationError::SimulationHeaderNotAfterBase;
        }
        return outcome::success();
    }

    Result<size_t> save_eth_simulate_log_entry(
        Block const &block, std::vector<Receipt> const &receipts,
        std::vector<std::vector<CallFrame>> const &call_frames,
        bytes32_t const &block_hash, std::vector<bytes32_t> const &txn_hashes,
        size_t carried_size, size_t const soft_max_size, nlohmann::json &result)
    {
        if (MONAD_UNLIKELY(
                call_frames.size() != block.transactions.size() ||
                receipts.size() != block.transactions.size() ||
                txn_hashes.size() != block.transactions.size())) {
            return SimulationError::InvalidData;
        }

        // NOTE(dhil): We may slightly over-estimate the size of the output
        // JSON/CBOR here, because we are basing our estimate on the size of the
        // in-memory representation.
        carried_size += rpc::eth_simulateV1::log_entry_size(
            block, receipts, call_frames, block_hash, txn_hashes);

        MONAD_ASSERT_THROW(
            carried_size <= soft_max_size,
            "output size exceeds maximum allowed size");

        auto const format_hex = [](auto const &b) {
            return std::format("0x{}", to_hex(b));
        };

        auto entry = nlohmann::json::object();

        entry[eth_simulate_json::calls] = nlohmann::json::array();
        auto &txns = entry[eth_simulate_json::calls];

        for (size_t tx_idx = 0; tx_idx < block.transactions.size(); ++tx_idx) {
            if (MONAD_UNLIKELY(call_frames[tx_idx].empty())) {
                return SimulationError::InvalidData;
            }
            auto call_result = nlohmann::json::object();

            call_result[eth_simulate_json::status] = std::format(
                "0x{:x}",
                call_frames[tx_idx][0].status == CallStatus::Success ? 1 : 0);
            call_result[eth_simulate_json::return_data] =
                format_hex(call_frames[tx_idx][0].output);
            call_result[eth_simulate_json::gas_used] =
                std::format("0x{:x}", call_frames[tx_idx][0].gas_used);

            size_t log_index_value = 0;
            if (call_frames[tx_idx][0].status == CallStatus::Success) {
                call_result[eth_simulate_json::logs] = nlohmann::json::array();
                for (auto const &log : receipts[tx_idx].logs) {
                    call_result[eth_simulate_json::logs].emplace_back(
                        nlohmann::json{
                            {eth_simulate_json::address,
                             format_hex(log.address)},
                            {eth_simulate_json::topics,
                             nlohmann::json::array()},
                            {eth_simulate_json::data, format_hex(log.data)},
                            {eth_simulate_json::block_number,
                             std::format("0x{:x}", block.header.number)},
                            {
                                eth_simulate_json::transaction_hash,
                                format_hex(txn_hashes[tx_idx]),
                            },
                            {
                                eth_simulate_json::transaction_index,
                                std::format("0x{:x}", tx_idx),
                            },
                            {eth_simulate_json::block_hash,
                             format_hex(block_hash)},
                            {
                                eth_simulate_json::log_index,
                                std::format("0x{:x}", log_index_value++),
                            },
                            // NOTE(dhil): Geth always emits logs with "removed"
                            // fixed to `false`.
                            {eth_simulate_json::removed, false},
                        });
                    for (auto const &topic : log.topics) {
                        call_result[eth_simulate_json::logs]
                            .back()[eth_simulate_json::topics]
                            .emplace_back(format_hex(topic));
                    }
                }
            }
            else {
                call_result[eth_simulate_json::error] = {
                    {eth_simulate_json::message,
                     eth_simulate_json::execution_reverted}};
            }

            txns.emplace_back(std::move(call_result));
        }

        // Add the output header.
        // TODO(dhil): Computing the correct information for some of these
        // fields currently requires a roundtrip to the db. However, in
        // simulation mode we only have readonly access to the db.

        entry[eth_simulate_json::hash] = format_hex(block_hash);
        entry[eth_simulate_json::parent_hash] =
            format_hex(block.header.parent_hash);
        entry[eth_simulate_json::sha3_uncles] =
            format_hex(block.header.ommers_hash);
        entry[eth_simulate_json::miner] = format_hex(block.header.beneficiary);
        {
            auto const encoded = rlp::encode_block(block);
            entry[eth_simulate_json::size] =
                std::format("0x{:x}", encoded.size());
        }
        // TODO(dhil): We currently do not have the means to compute the state
        // root.
        entry[eth_simulate_json::state_root] =
            format_hex(block.header.state_root);
        entry[eth_simulate_json::transactions_root] =
            format_hex(block.header.transactions_root);
        entry[eth_simulate_json::receipts_root] =
            format_hex(block.header.receipts_root);
        entry[eth_simulate_json::logs_bloom] = format_hex(byte_string_view{
            block.header.logs_bloom.data(), block.header.logs_bloom.size()});
        entry[eth_simulate_json::difficulty] =
            std::format("0x{}", to_string(block.header.difficulty, 16));
        entry[eth_simulate_json::number] =
            std::format("0x{:x}", block.header.number);
        entry[eth_simulate_json::gas_limit] =
            std::format("0x{:x}", block.header.gas_limit);
        entry[eth_simulate_json::gas_used] =
            std::format("0x{:x}", block.header.gas_used);
        entry[eth_simulate_json::timestamp] =
            std::format("0x{:x}", block.header.timestamp);
        entry[eth_simulate_json::extra_data] =
            format_hex(block.header.extra_data);
        entry[eth_simulate_json::mix_hash] =
            format_hex(block.header.prev_randao);
        entry[eth_simulate_json::nonce] = format_hex(byte_string_view{
            block.header.nonce.data(), block.header.nonce.size()});
        // Like geth, report exactly the optional fields the fork puts in the
        // header, so that the reported fields hash to the reported hash.
        if (block.header.base_fee_per_gas.has_value()) {
            entry[eth_simulate_json::base_fee_per_gas] = std::format(
                "0x{}", to_string(*block.header.base_fee_per_gas, 16));
        }
        if (block.header.withdrawals_root.has_value()) {
            entry[eth_simulate_json::withdrawals_root] =
                format_hex(*block.header.withdrawals_root);
        }
        if (block.header.blob_gas_used.has_value()) {
            entry[eth_simulate_json::blob_gas_used] =
                std::format("0x{:x}", *block.header.blob_gas_used);
        }
        if (block.header.excess_blob_gas.has_value()) {
            entry[eth_simulate_json::excess_blob_gas] =
                std::format("0x{:x}", *block.header.excess_blob_gas);
        }
        if (block.header.parent_beacon_block_root.has_value()) {
            entry[eth_simulate_json::parent_beacon_block_root] =
                format_hex(*block.header.parent_beacon_block_root);
        }
        if (block.header.requests_hash.has_value()) {
            entry[eth_simulate_json::requests_hash] =
                format_hex(*block.header.requests_hash);
        }
        if (block.header.block_access_list_hash.has_value()) {
            entry[eth_simulate_json::block_access_list_hash] =
                format_hex(*block.header.block_access_list_hash);
        }
        if (block.header.slot_number.has_value()) {
            entry[eth_simulate_json::slot_number] =
                std::format("0x{:x}", *block.header.slot_number);
        }
        {
            entry[eth_simulate_json::uncles] = nlohmann::json::array();
            for (auto const &uncle : block.ommers) {
                entry[eth_simulate_json::uncles].emplace_back(format_hex(
                    to_bytes(keccak256(rlp::encode_block_header(uncle)))));
            }
        }
        {
            entry[eth_simulate_json::transactions] = nlohmann::json::array();
            for (auto const &txn_hash : txn_hashes) {
                entry[eth_simulate_json::transactions].emplace_back(
                    format_hex(txn_hash));
            }
        }
        {
            entry[eth_simulate_json::withdrawals] = nlohmann::json::array();
            for (auto const &withdrawal :
                 block.withdrawals.value_or(std::vector<Withdrawal>{})) {
                entry[eth_simulate_json::withdrawals].emplace_back(
                    nlohmann::json{
                        {eth_simulate_json::index,
                         std::format("0x{:x}", withdrawal.index)},
                        {eth_simulate_json::validator_index,
                         std::format("0x{:x}", withdrawal.validator_index)},
                        {eth_simulate_json::amount,
                         std::format("0x{:x}", withdrawal.amount)},
                        {eth_simulate_json::address,
                         std::format("0x{}", to_hex(withdrawal.recipient))},
                    });
            }
        }

        result.emplace_back(std::move(entry));
        return carried_size;
    }

    // Returns the base fee of a simulated block whose parent is `parent`.
    std::optional<uint256_t> simulated_base_fee(
        std::optional<uint256_t> const &base_fee_override,
        BlockHeader const &parent, Simulation const &execution_mode)
    {
        if (base_fee_override.has_value()) {
            return base_fee_override;
        }
        if (inherit_base_fee(execution_mode)) {
            // On Ethereum configuration we ought to compute the base fee using
            // the EIP-1559 formula for computing the base fee for the next
            // block -- however, the code base does not implement this part of
            // EIP-1559, so we use the Monad rule of inheriting the parent's
            // base fee instead.
            return parent.base_fee_per_gas;
        }
        return std::nullopt;
    }

    // Fills the fork-dependent fields of a simulated block header that
    // do not depend on its execution, following geth's eth_simulateV1.
    template <Traits traits>
    Result<void> prepare_block_header(
        Chain const &chain, BlockHeader const &parent, Block &block)
    {
        BlockHeader &header = block.header;

        if constexpr (!traits::eip_3675_active()) {
            header.difficulty = parent.difficulty;
        }

        if constexpr (traits::eip_1559_header_active()) {
            if (!header.base_fee_per_gas.has_value()) {
                header.base_fee_per_gas = uint256_t{0};
            }
        }
        else {
            header.base_fee_per_gas = std::nullopt;
        }

        // Monad does not support withdrawals, but like a real Monad block a
        // simulated one carries an empty withdrawal list, whose root is
        // `NULL_ROOT`. Withdrawal overrides are rejected or dropped on Monad
        // before the block is built.
        if constexpr (traits::eip_4895_active()) {
            if constexpr (is_monad_trait_v<traits>) {
                MONAD_ASSERT_THROW(
                    !block.withdrawals.has_value() ||
                        block.withdrawals->empty(),
                    "simulated Monad block carries withdrawals");
            }
            if (!block.withdrawals.has_value()) {
                block.withdrawals.emplace();
            }
            std::vector<byte_string> encoded_withdrawals;
            encoded_withdrawals.reserve(block.withdrawals->size());
            for (Withdrawal const &withdrawal : *block.withdrawals) {
                encoded_withdrawals.emplace_back(
                    rlp::encode_withdrawal(withdrawal));
            }
            header.withdrawals_root = ordered_trie_root(encoded_withdrawals);
        }
        else {
            block.withdrawals = std::nullopt;
            header.withdrawals_root = std::nullopt;
        }

        if constexpr (traits::eip_4844_header_active()) {
            header.excess_blob_gas =
                parent.excess_blob_gas.has_value()
                    ? calc_excess_blob_gas<traits>(
                          parent, chain.get_blob_schedule(header.timestamp))
                    : 0;
            uint64_t blob_gas_used = 0;
            for (Transaction const &tx : block.transactions) {
                blob_gas_used += get_total_blob_gas(tx);
            }
            header.blob_gas_used = blob_gas_used;
        }

        if constexpr (!traits::eip_4788_active()) {
            header.parent_beacon_block_root = std::nullopt;
        }

        // The `execute_block` requires an Ethereum block to carry a requests
        // hash. Simulation does not validate it (see
        // `skip_requests_hash_validation`), so this placeholder is replaced by
        // the computed hash after execution (see `complete_header`).
        if constexpr (traits::eip_7685_header_active()) {
            header.requests_hash = bytes32_t{};
        }

        if constexpr (traits::eip_7843_active()) {
            // TODO(dhil): Compute block access list.
            header.block_access_list_hash = bytes32_t{};
            header.slot_number = parent.slot_number.has_value()
                                     ? parent.slot_number.value() + 1
                                     : 0;
        }

        if constexpr (traits::eip_4844_active()) {
            if (MONAD_UNLIKELY(
                    block.header.blob_gas_used.value() >
                    max_blob_gas_per_block(
                        chain.get_blob_schedule(block.header.timestamp)))) {
                return BlockError::GasAboveLimit;
            }
        }

        if constexpr (is_evm_trait_v<traits>) {
            std::vector<byte_string> encoded_transactions;
            encoded_transactions.reserve(block.transactions.size());
            for (Transaction const &tx : block.transactions) {
                encoded_transactions.emplace_back(rlp::encode_transaction(tx));
            }
            header.transactions_root = ordered_trie_root(encoded_transactions);
        }

        return outcome::success();
    }

    // Finish the header by filling in the receipts root, logs bloom, and
    // requests hash if available.
    void complete_header(
        BlockHeader &header, std::vector<Receipt> const &receipts,
        std::optional<bytes32_t> const &requests_hash)
    {
        if (requests_hash.has_value()) {
            header.requests_hash = requests_hash;
        }
        std::vector<byte_string> encoded_receipts;
        encoded_receipts.reserve(receipts.size());
        for (Receipt const &receipt : receipts) {
            encoded_receipts.emplace_back(rlp::encode_receipt(receipt));
        }
        header.receipts_root = ordered_trie_root(encoded_receipts);
        header.logs_bloom = compute_bloom(receipts);
    }

    // Executes one simulated block under the fork rules active at its
    // header.
    template <Traits traits>
    Result<std::vector<Receipt>> eth_simulate_execute_block(
        Chain const &chain, BlockHeader const &parent, Block &block,
        std::vector<Address> const &senders,
        std::vector<std::vector<std::optional<Address>>> const &authorities,
        BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
        fiber::FiberGroup &tx_exec_pool,
        std::vector<std::unique_ptr<CallTracerBase>> &call_tracers,
        std::vector<std::unique_ptr<trace::StateTracer>> &state_tracers,
        ChainContextBuffer &context_buffer,
        bool const emit_native_transfer_logs,
        ExecutionEventRecorder *const exec_recorder,
        Simulation const &execution_mode)
    {
        // Populate fork-dependent header fields.
        BOOST_OUTCOME_TRY(prepare_block_header<traits>(chain, parent, block));

        auto block_metrics = BlockMetrics{};
        trace::StateTracer system_call_state_tracer{std::monostate{}};
        auto chain_context =
            context_buffer.advance<traits>(senders, authorities);
        chain_context.mode = execution_mode;

        record_block_start(
            exec_recorder,
            bytes32_t{block.header.number},
            chain.get_chain_id(),
            block.header,
            block.header.parent_hash,
            block.header.number,
            0,
            uint128_t{block.header.timestamp} * 1'000'000'000UL,
            block.transactions.size(),
            std::nullopt,
            std::nullopt);
        record_block_marker_event(
            exec_recorder, MONAD_EXEC_BLOCK_PERF_EVM_ENTER);
        std::optional<bytes32_t> requests_hash;
        BOOST_OUTCOME_TRY(
            auto receipts,
            execute_block<traits>(
                chain,
                block,
                senders,
                authorities,
                block_state,
                block_hash_buffer,
                tx_exec_pool,
                block_metrics,
                call_tracers,
                state_tracers,
                system_call_state_tracer,
                chain_context,
                exec_recorder,
                emit_native_transfer_logs,
                &requests_hash));
        record_block_marker_event(
            exec_recorder, MONAD_EXEC_BLOCK_PERF_EVM_EXIT);

        complete_header(block.header, receipts, requests_hash);
        return receipts;
    }

    template <Traits base_traits>
    Result<std::vector<Receipt>> eth_simulate_dispatch_block(
        Chain const &chain, BlockHeader const &parent, Block &block,
        std::vector<Address> const &senders,
        std::vector<std::vector<std::optional<Address>>> const &authorities,
        BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
        fiber::FiberGroup &tx_exec_pool,
        std::vector<std::unique_ptr<CallTracerBase>> &call_tracers,
        std::vector<std::unique_ptr<trace::StateTracer>> &state_tracers,
        ChainContextBuffer &context_buffer,
        bool const emit_native_transfer_logs,
        ExecutionEventRecorder *const exec_recorder,
        Simulation const &execution_mode)
    {
        if constexpr (is_monad_trait_v<base_traits>) {
            auto const *const monad_chain =
                dynamic_cast<MonadChain const *>(&chain);
            MONAD_ASSERT_THROW(
                monad_chain, "Failed to cast chain to MonadChain");
            auto const rev =
                monad_chain->get_monad_revision(block.header.timestamp);
            SWITCH_MONAD_TRAITS(
                eth_simulate_execute_block,
                chain,
                parent,
                block,
                senders,
                authorities,
                block_state,
                block_hash_buffer,
                tx_exec_pool,
                call_tracers,
                state_tracers,
                context_buffer,
                emit_native_transfer_logs,
                exec_recorder,
                execution_mode);
        }
        else {
            auto const rev =
                chain.get_revision(block.header.number, block.header.timestamp);
            SWITCH_EVM_TRAITS(
                eth_simulate_execute_block,
                chain,
                parent,
                block,
                senders,
                authorities,
                block_state,
                block_hash_buffer,
                tx_exec_pool,
                call_tracers,
                state_tracers,
                context_buffer,
                emit_native_transfer_logs,
                exec_recorder,
                execution_mode);
        }
        MONAD_ASSERT_THROW(
            false, "Unreachable code reached in eth_simulate_dispatch_block");
    }

    template <Traits traits>
    Result<nlohmann::json> eth_simulate_impl(
        Chain const &chain, std::vector<std::vector<Transaction>> calls,
        BlockHeader const &base_header, uint64_t const base_block_number,
        bytes32_t const &block_id, bytes32_t const &grandparent_id,
        std::vector<std::vector<Address>> senders,
        std::vector<std::vector<std::vector<std::optional<Address>>>>
            authorities,
        mpt::Db *const db, vm::VM &vm, fiber::FiberGroup &tx_exec_pool,
        struct monad_state_override_vec const &state_overrides,
        struct monad_block_override_vec const &block_overrides,
        monad_eth_simulate_config const &config,
        Simulation const execution_mode,
        ExecutionEventRecorder *const exec_recorder)
    {
        // TODO(dhil): Decide on the default timestamp increment.
        static constexpr uint64_t DEFAULT_TIMESTAMP_INCREMENT = 1;

        // TODO(dhil): Once we have endowed the C API with error codes, then
        // this error should be returned at startup time rather than request
        // submission time.
        if (MONAD_UNLIKELY(config.max_blocks > EthSimulateBlockHashBuffer::N)) {
            return Result<nlohmann::json>::error_type{
                SimulationError::UnsupportedMaxBlocksValue};
        }

        if (MONAD_UNLIKELY(
                calls.size() != senders.size() ||
                calls.size() != authorities.size() ||
                calls.size() != state_overrides.size ||
                calls.size() != block_overrides.size)) {
            return Result<nlohmann::json>::error_type{
                SimulationError::InvalidInput};
        }

        for (size_t i = 0; i < calls.size(); ++i) {
            if (MONAD_UNLIKELY(
                    calls[i].size() != senders[i].size() ||
                    calls[i].size() != authorities[i].size())) {
                return Result<nlohmann::json>::error_type{
                    SimulationError::InvalidInput};
            }
        }

        // Validate the inputs before constructing the simulation objects. This
        // validation procedure returns an error on bad input.
        BOOST_OUTCOME_TRY(eth_simulate_validate_inputs(
            config.max_blocks,
            DEFAULT_TIMESTAMP_INCREMENT,
            calls,
            block_overrides,
            state_overrides,
            base_header,
            is_monad_trait_v<traits>));

        // Calculate the maximum size of the in-memory structures that we are
        // willing to materialize this simulation.
        size_t const soft_max_size = padded_max_size(config.max_output_size);

        StateDb state_db{db};
        state_db.get().set_block_and_prefix(base_block_number, block_id);

        // Initialize the chain context buffer. Without a database the
        // transactions of the parent and grandparent blocks are unavailable,
        // so their contexts are left empty.
        auto context_buffer = ChainContextBuffer{};
        // Load grandparent context if available.
        if (MONAD_LIKELY(db != nullptr && base_block_number > 0)) {
            auto const grandparent_transactions = monad::get_transactions(
                *db, base_block_number - 1, grandparent_id);
            if (MONAD_UNLIKELY(!grandparent_transactions.has_value())) {
                return Result<nlohmann::json>::error_type{
                    SimulationError::TransactionsContextUnavailable};
            }
            auto const &[grandparent_senders, grandparent_authorities] =
                recover_senders_and_authorities(
                    grandparent_transactions.assume_value());
            context_buffer.advance<traits>(
                grandparent_senders, grandparent_authorities);
        }
        // Load parent context.
        std::optional<bytes32_t> base_block_hash = std::nullopt;
        if (MONAD_LIKELY(db != nullptr)) {
            auto const parent_transactions =
                monad::get_transactions(*db, base_block_number, block_id);
            if (MONAD_UNLIKELY(!parent_transactions.has_value())) {
                return Result<nlohmann::json>::error_type{
                    SimulationError::TransactionsContextUnavailable};
            }
            auto const &[parent_senders, parent_authorities] =
                recover_senders_and_authorities(
                    parent_transactions.assume_value());
            context_buffer.advance<traits>(parent_senders, parent_authorities);

            // If the base block is in-flight then we compute a mock block hash
            // using the header and the loaded transactions.
            if (block_id != bytes32_t{}) {
                Block const base_block{
                    .header = base_header,
                    .transactions = parent_transactions.assume_value(),
                };
                base_block_hash =
                    to_bytes(keccak256(rlp::encode_block(base_block)));
            }
        }
        else {
            // The base block hash cannot be read from a database, so derive
            // it from the base header.
            base_block_hash =
                to_bytes(keccak256(rlp::encode_block_header(base_header)));
        }

        // Instantiate the block hash buffer. We simulate on top of the base
        // block, thus the head block is `base_block_number + 1`.
        EthSimulateBlockHashBuffer block_hash_buffer{
            db, base_block_number + 1, base_block_hash};

        // Simulate blocks including possibly synthetic blocks.
        auto result = nlohmann::json::array();
        BlockHeader header = base_header;
        std::vector<std::vector<CallFrame>> const empty_call_frames{};
        uint64_t gas_consumed_so_far = 0;
        size_t carried_size = sizeof(nlohmann::json::array_t);

        auto block_state = BlockState{state_db.get(), vm};
        for (size_t block_idx = 0; block_idx < calls.size(); ++block_idx) {
            auto const &bo = block_overrides.overrides[block_idx];

            // First we have to check whether we need to insert synthetic blocks
            // to fill in the gap between the previous block and block induced
            // by `block_idx`.
            size_t const gap =
                bo.number.value_or(header.number + 1) - header.number;
            // No-op for gap == 1.
            for (size_t i = 1; i < gap; ++i) {
                Block synthetic_block{
                    .header =
                        BlockHeader{
                            .parent_hash = block_hash_buffer.get(header.number),
                            .number = header.number + 1,
                            // NOTE(dhil): Synthetic blocks carry forward the
                            // previous gas limit.
                            .gas_limit = header.gas_limit,
                            // TODO(dhil): Better Monad timestamp simulation
                            // (e.g. pack multiple blocks into the same
                            // timestamp).
                            .timestamp =
                                header.timestamp + DEFAULT_TIMESTAMP_INCREMENT,
                            // NOTE(dhil): Synthetic blocks carry forward the
                            // block beneficiary.
                            .beneficiary = header.beneficiary,
                            .base_fee_per_gas = simulated_base_fee(
                                std::nullopt, header, execution_mode),
                            .parent_beacon_block_root = bytes32_t{},
                        },
                };

                auto call_tracers =
                    std::vector<std::unique_ptr<CallTracerBase>>{};
                auto state_tracers =
                    std::vector<std::unique_ptr<trace::StateTracer>>{};

                static std::vector<Address> const empty_senders{};
                static std::vector<std::vector<std::optional<Address>>> const
                    empty_authorities{};

                BOOST_OUTCOME_TRY(
                    auto const receipts,
                    eth_simulate_dispatch_block<traits>(
                        chain,
                        header,
                        synthetic_block,
                        empty_senders,
                        empty_authorities,
                        block_state,
                        block_hash_buffer,
                        tx_exec_pool,
                        call_tracers,
                        state_tracers,
                        context_buffer,
                        config.emit_native_transfer_logs,
                        exec_recorder,
                        execution_mode));

                // NOTE(dhil): Synthetic blocks are free, so we don't update
                // `gas_consumed_so_far`.

                bytes32_t const synthetic_block_hash = to_bytes(keccak256(
                    rlp::encode_block_header(synthetic_block.header)));
                block_hash_buffer.advance(synthetic_block_hash);

                (void)record_block_result(
                    exec_recorder,
                    BlockExecOutput{
                        .eth_header = synthetic_block.header,
                        .eth_block_hash = synthetic_block_hash});
                if (config.event_record_opts.emit_mock_consensus_events) {
                    record_mock_consensus_events(
                        exec_recorder,
                        bytes32_t{synthetic_block.header.number},
                        synthetic_block.header.number);
                }

                BOOST_OUTCOME_TRY(
                    carried_size,
                    save_eth_simulate_log_entry(
                        synthetic_block,
                        receipts,
                        empty_call_frames,
                        synthetic_block_hash,
                        {},
                        carried_size,
                        soft_max_size,
                        result));

                header = synthetic_block.header;
            }
            // By this point it must be the case that the distance between the
            // previous block and the block we are about to construct is
            // exactly 1.
            if (MONAD_UNLIKELY(
                    bo.number.value_or(header.number + 1) - header.number !=
                    1)) {
                return Result<nlohmann::json>::error_type{
                    SimulationError::InvalidBlockGap};
            }

            // Construct the block header.
            BlockHeader const current_header{
                .parent_hash = block_hash_buffer.get(header.number),
                .prev_randao = bo.prev_randao.value_or(bytes32_t{}),
                // NOTE(dhil): The possible increment by one is correct by
                // construction of the synthetic blocks.
                .number = bo.number.value_or(header.number + 1),
                // NOTE(dhil): The default is to inherit the **previous**
                // header's gas limit irrespective of whether it is a real
                // block, a synthetic block, or a user-defined block.
                .gas_limit = bo.gas_limit.value_or(header.gas_limit),
                // TODO(dhil): Better Monad timestamp simulation (e.g. pack
                // multiple blocks into the same timestamp).
                .timestamp = bo.time.value_or(
                    header.timestamp + DEFAULT_TIMESTAMP_INCREMENT),
                .beneficiary = bo.fee_recipient.value_or(header.beneficiary),
                .base_fee_per_gas = simulated_base_fee(
                    bo.base_fee_per_gas, header, execution_mode),
                .parent_beacon_block_root = bytes32_t{},
            };

            // Construct state
            // State overrides are applied with an incarnation in the *previous*
            // block, rather than with the current header's block number.
            // TODO(ken): state overrides are not recorded by execution events,
            //   but eventually should be. This will wait until the release of
            //   the execution events V2 schema
            auto const override_incarnation = Incarnation{
                base_block_number + block_idx, Incarnation::LAST_TX - 1u};
            apply_state_overrides(
                block_state,
                override_incarnation,
                state_overrides.overrides[block_idx]);

            // Assign each transaction the sender's next nonce. The transactions
            // keep the zero signature they arrive with: simulation skips the
            // signature check, so their hashes cover the zero signature.
            {
                State state{block_state, override_incarnation};

                for (size_t tx_idx = 0; tx_idx < calls[block_idx].size();
                     ++tx_idx) {
                    Transaction &tx = calls[block_idx][tx_idx];

                    tx.nonce = state.get_nonce(senders[block_idx][tx_idx]);
                    state.set_nonce(senders[block_idx][tx_idx], tx.nonce + 1);
                }
            }

            auto call_frames = std::vector<std::vector<CallFrame>>{};
            call_frames.reserve(calls[block_idx].size());
            auto call_tracers = std::vector<std::unique_ptr<CallTracerBase>>{};
            call_tracers.reserve(calls[block_idx].size());
            auto state_tracers =
                std::vector<std::unique_ptr<trace::StateTracer>>{};
            state_tracers.reserve(calls[block_idx].size());

            size_t const remaining_size =
                config.max_output_size > carried_size
                    ? config.max_output_size - carried_size
                    : 0;
            size_t const call_tracer_max_size = std::max<size_t>(
                1UL, // 1 byte minimum.
                remaining_size /
                    std::max<size_t>(1UL, calls[block_idx].size()));

            for (Transaction const &tx : calls[block_idx]) {
                call_frames.emplace_back();
                call_tracers.emplace_back(std::make_unique<CallTracer>(
                    tx, call_frames.back(), call_tracer_max_size));
                state_tracers.emplace_back(
                    std::make_unique<trace::StateTracer>());
            }

            auto block = Block{
                .header = current_header,
                .transactions = std::move(calls[block_idx]),
                .withdrawals =
                    is_monad_trait_v<traits> ? std::nullopt : bo.withdrawals,
            };

            BOOST_OUTCOME_TRY(
                auto const receipts,
                eth_simulate_dispatch_block<traits>(
                    chain,
                    header,
                    block,
                    senders[block_idx],
                    authorities[block_idx],
                    block_state,
                    block_hash_buffer,
                    tx_exec_pool,
                    call_tracers,
                    state_tracers,
                    context_buffer,
                    config.emit_native_transfer_logs,
                    exec_recorder,
                    execution_mode));

            for (auto const &call_tracer : call_tracers) {
                static_cast<CallTracer const &>(*call_tracer)
                    .check_size_limit();
            }

            // The next block derives its defaults from the executed header.
            BlockHeader const executed_header = block.header;

            // Receipts have cumulative gas_used (YP eq. 22), so
            // the last receipt's value is the total for the block.
            uint64_t const gas_used = static_cast<uint64_t>(
                receipts.empty() ? 0 : receipts.back().gas_used);

            // Check whether the gas limit has been exceeded.
            // Gas accumulator overflow check.
            if (MONAD_UNLIKELY(
                    gas_used > 0 &&
                    gas_consumed_so_far >
                        std::numeric_limits<uint64_t>::max() - gas_used)) {
                return Result<nlohmann::json>::error_type{
                    SimulationError::GasLimitExceeded};
            }
            // No overflow. Add the consumed gas.
            gas_consumed_so_far += gas_used;
            // We may have exceeded the gas limit.
            if (MONAD_UNLIKELY(gas_consumed_so_far > config.gas_limit)) {
                return Result<nlohmann::json>::error_type{
                    SimulationError::GasLimitExceeded};
            }

            // Patch up the block header for results reporting.
            block.header.gas_used = gas_used;
            if constexpr (is_monad_trait_v<traits>) {
                if (!bo.gas_limit.has_value() && header.gas_limit == 0) {
                    block.header.gas_limit = gas_used;
                }
            }

            bytes32_t const block_hash =
                to_bytes(keccak256(rlp::encode_block_header(block.header)));
            block_hash_buffer.advance(block_hash);

            (void)record_block_result(
                exec_recorder,
                BlockExecOutput{
                    .eth_header = block.header, .eth_block_hash = block_hash});
            if (config.event_record_opts.emit_mock_consensus_events) {
                record_mock_consensus_events(
                    exec_recorder,
                    bytes32_t{block.header.number},
                    block.header.number);
            }

            std::vector<bytes32_t> txn_hashes{};
            txn_hashes.reserve(block.transactions.size());
            for (Transaction const &txn : block.transactions) {
                txn_hashes.emplace_back(
                    to_bytes(keccak256(rlp::encode_transaction(txn))));
            }

            BOOST_OUTCOME_TRY(
                carried_size,
                save_eth_simulate_log_entry(
                    block,
                    receipts,
                    call_frames,
                    block_hash,
                    txn_hashes,
                    carried_size,
                    soft_max_size,
                    result));

            header = executed_header;
        }

        return result;
    }

    void
    record_eth_simulate_exception(ExecutionEventRecorder *const exec_recorder)
    {
        // If we have an active recorder and an open block, record
        // termination-by-exception as the POSIX domain error code ECANCELED
        if (exec_recorder != nullptr &&
            exec_recorder->get_block_start_seqno() != 0) {
            (void)record_block_result(
                exec_recorder,
                BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE::errc::
                    operation_canceled);
        }
    }

    // Constructs the chain for an eth_simulateV1 request. A non-negative
    // `config.revision` fixes the fork of every simulated block.
    Result<std::unique_ptr<Chain>> make_eth_simulate_chain(
        monad_eth_simulate_config const &config, BlockHeader const &base_header)
    {
        auto chain = make_chain(config.chain_config);
        if (config.revision < 0) {
            // EthereumMainnet::get_revision asserts on blocks before the
            // earliest supported fork. Simulated blocks only move forward from
            // the base block,  so checking the base block suffices.
            if (MONAD_UNLIKELY(
                    config.chain_config == CHAIN_CONFIG_ETHEREUM_MAINNET &&
                    base_header.timestamp <
                        eth_forks::SHANGHAI_ACTIVATION_TIMESTAMP &&
                    base_header.number <
                        constants::EARLIEST_SUPPORTED_ETH_BLOCK_NUMBER)) {
                return SimulationError::UnsupportedBaseRevision;
            }
            return chain;
        }
        if (MONAD_UNLIKELY(
                config.chain_config != CHAIN_CONFIG_ETHEREUM_MAINNET &&
                config.chain_config != CHAIN_CONFIG_HIVE_NET)) {
            return SimulationError::RevisionPinningNotSupported;
        }
        // Range-check before the cast: out-of-range enum values are undefined.
        if (MONAD_UNLIKELY(
                config.revision > static_cast<int32_t>(EvmRevision::Max) ||
                !SimulateEvmChain::is_supported_revision(
                    static_cast<EvmRevision>(config.revision)))) {
            return SimulationError::UnsupportedPinnedRevision;
        }
        return std::unique_ptr<Chain>{std::make_unique<SimulateEvmChain>(
            std::move(chain), static_cast<EvmRevision>(config.revision))};
    }
}

namespace monad
{
    quill::Logger *tracer = nullptr;
}

void monad_executor_result_release(monad_executor_result *const result)
{
    MONAD_ASSERT(result);
    if (result->output_data) {
        delete[] result->output_data;
    }

    if (result->message) {
        free(result->message);
    }

    if (result->encoded_trace) {
        delete[] result->encoded_trace;
    }

    delete result;
}

namespace
{
    struct Pool
    {
        enum class Type
        {
            low,
            high
        };

        Pool(Type const type, monad_executor_pool_config const &config)
            : type(type)
            , limit(config.queue_limit)
            , timeout(std::chrono::seconds(config.timeout_sec))
            , pool(config.num_threads, config.num_fibers, true)
        {
        }

        monad_executor_pool_state get_state() const
        {
            return monad_executor_pool_state{
                .num_fibers = pool.num_fibers(),
                .executing_count =
                    executing_count.load(std::memory_order_relaxed),
                .queued_count = queued_count.load(std::memory_order_relaxed),
                .queue_limit = limit,
                .queue_full_count =
                    queue_full_count.load(std::memory_order_relaxed),
            };
        }

        bool try_enqueue()
        {
            auto const current = queued_count.load(std::memory_order_relaxed);
            if (current >= limit) {
                queue_full_count.fetch_add(1, std::memory_order_relaxed);
                return false;
            }
            queued_count.fetch_add(1, std::memory_order_relaxed);
            return true;
        }

        Type type;

        // Maximum number of requests in the queue.
        unsigned limit;

        // Timeout request if it failed to be scheduled in this time.
        std::chrono::seconds timeout;

        // Number of requests currently in the queue.
        std::atomic<unsigned> queued_count{0};

        // Number of requests currently being executed.
        std::atomic<unsigned> executing_count{0};

        // Number of queue full conditions.
        std::atomic<uint64_t> queue_full_count{0};

        // Underlying fiber pool.
        fiber::PriorityPool pool;
    };

    // Group wraps a FiberGroup with additional tracking metadata.
    // Unlike Pool which owns its threads, Group references a shared
    // FiberThreadPool.
    struct Group
    {
        Group(
            unsigned const queue_limit, std::chrono::seconds const timeout,
            std::unique_ptr<fiber::FiberGroup> group)
            : limit(queue_limit)
            , timeout(timeout)
            , group(std::move(group))
        {
        }

        monad_executor_pool_state get_state() const
        {
            return monad_executor_pool_state{
                .num_fibers = group->num_fibers(),
                .executing_count =
                    executing_count.load(std::memory_order_relaxed),
                .queued_count = queued_count.load(std::memory_order_relaxed),
                .queue_limit = limit,
                .queue_full_count =
                    queue_full_count.load(std::memory_order_relaxed),
            };
        }

        bool try_enqueue()
        {
            auto const current = queued_count.load(std::memory_order_relaxed);
            if (current >= limit) {
                queue_full_count.fetch_add(1, std::memory_order_relaxed);
                return false;
            }
            queued_count.fetch_add(1, std::memory_order_relaxed);
            return true;
        }

        // Maximum number of requests in the queue.
        unsigned limit;

        // Timeout request if it failed to be scheduled in this time.
        std::chrono::seconds timeout;

        // Number of requests currently in the queue.
        std::atomic<unsigned> queued_count{0};

        // Number of requests currently being executed.
        std::atomic<unsigned> executing_count{0};

        // Number of queue full conditions.
        std::atomic<uint64_t> queue_full_count{0};

        // Underlying fiber group (references shared thread pool).
        std::unique_ptr<fiber::FiberGroup> group;
    };
}

struct monad_executor
{
    // IMPORTANT: members are destroyed in reverse declaration order. Pools and
    // fiber groups drain queued requests on destruction, so each is declared
    // after every member those requests use (including other pools).

    // Null when the executor runs without a database, in which case requests
    // execute against an empty world (see `NullDb`).
    std::unique_ptr<mpt::Db> db_;

    // Secondary timeline, opened when active; shares db_'s service thread
    // and node cache. On archive nodes after the offline promote this is the
    // frozen slot-encoded history that serves pre-cutoff versions the
    // page-encoded primary does not have.
    std::optional<mpt::Db> secondary_db_;

    // The private domain whose database this is, if it is one's.
    std::optional<uint64_t> domain_chain_id_;

    // Whose rules this executor's requests execute by.
    ChainKind chain_kind() const
    {
        return domain_chain_id_.has_value() ? ChainKind::PrivateDomain
                                            : ChainKind::Public;
    }

    // The VM for executing eth calls needs to unconditionally use the
    // interpreter rather than the compiler. If it uses the compiler, then
    // out-of-gas errors can be misreported as generic failures.
    vm::VM vm_{vm::VM::InterpreterOnly};

    Pool high_gas_pool_;
    Pool low_gas_pool_;

    // Shared thread pool for trace operations (reduces thread count)
    fiber::FiberThreadPool trace_thread_pool_;

    // Fiber groups sharing the trace thread pool
    Group trace_tx_exec_group_; // Executes transactions within trace blocks
    Group trace_block_group_; // Limits concurrent trace requests

    // Sequence number for each call. This is used as a priority of the request,
    // requests started earlier have higher priority.
    std::atomic<uint64_t> call_seq_no_{0};

    static mpt::ReadOnlyOnDiskDbConfig make_db_config(
        std::string const &triedb_path, uint64_t const node_lru_max_mem)
    {
        std::error_code ec;
        MONAD_ASSERT_PRINTF(
            !std::filesystem::is_directory(triedb_path, ec),
            "%s is a directory, but a database is the single storage device it "
            "lives on; name that device.",
            triedb_path.c_str());
        return mpt::ReadOnlyOnDiskDbConfig{
            .dbname_path = triedb_path, .node_lru_max_mem = node_lru_max_mem};
    }

    // The primary owns everything from its earliest version upward; only
    // versions below that floor fall through to the secondary (the strictly
    // older history). Availability is re-validated inside the read path, so
    // a version trimmed between here and the read fails the same way it
    // always has. Returns null when the executor runs without a database.
    mpt::Db *select_db(uint64_t const block_number)
    {
        if (db_ == nullptr) {
            return nullptr;
        }
        if (block_number >= db_->get_earliest_version() ||
            !secondary_db_.has_value()) {
            return db_.get();
        }
        return &*secondary_db_;
    }

    monad_executor(
        monad_executor_pool_config const &low_pool_config,
        monad_executor_pool_config const &high_pool_config,
        monad_executor_pool_config const &block_pool_config,
        unsigned const tx_exec_num_fibers, uint64_t const node_lru_max_mem,
        std::optional<std::string> const &triedb_path,
        std::optional<uint64_t> const domain_chain_id)
        : db_{
              triedb_path.has_value()
                  ? std::make_unique<mpt::Db>(
                        make_db_config(*triedb_path, node_lru_max_mem))
                  : nullptr}
        , secondary_db_{db_ ? db_->open_secondary_timeline() : std::nullopt}
        , domain_chain_id_{domain_chain_id}
        , high_gas_pool_{Pool::Type::high, high_pool_config}
        , low_gas_pool_{Pool::Type::low, low_pool_config}
        , trace_thread_pool_{block_pool_config.num_threads, true}
        , trace_tx_exec_group_{
              block_pool_config.queue_limit,
              std::chrono::seconds(block_pool_config.timeout_sec),
              trace_thread_pool_.create_fiber_group(tx_exec_num_fibers)}
        , trace_block_group_{
              block_pool_config.queue_limit,
              std::chrono::seconds(block_pool_config.timeout_sec),
              trace_thread_pool_.create_fiber_group(block_pool_config.num_fibers)}
    {
        MONAD_ASSERT(!db_ || db_->is_read_only());
        MONAD_ASSERT(!secondary_db_ || secondary_db_->is_read_only());
    }

    monad_executor(monad_executor const &) = delete;
    monad_executor &operator=(monad_executor const &) = delete;

    Simulation make_simulation(bool const strict_validation) const
    {
        bytes32_t seed;
        MONAD_ASSERT(
            RAND_bytes(seed.bytes, sizeof(seed.bytes)) == 1,
            "failed to generate the simulation seed");
        return Simulation{strict_validation, chain_kind(), seed};
    }

    void execute_eth_call(
        monad_chain_config const chain_config, Transaction const &txn,
        BlockHeader const &block_header, Address const &sender,
        uint64_t const block_number, bytes32_t const &block_id,
        monad_state_override const *const overrides,
        void (*complete)(monad_executor_result *, void *user), void *const user,
        monad_tracer_config const tracer_config,
        size_t const call_tracer_max_size, bool const gas_specified)
    {
        monad_executor_result *const result = new monad_executor_result();

        Pool *pool =
            gas_specified && txn.gas_limit > MONAD_ETH_CALL_LOW_GAS_LIMIT
                ? &high_gas_pool_
                : &low_gas_pool_;

        submit_eth_call_to_pool(
            chain_config,
            txn,
            block_header,
            sender,
            block_number,
            block_id,
            overrides,
            complete,
            user,
            tracer_config,
            call_tracer_max_size,
            gas_specified,
            std::chrono::steady_clock::now(),
            call_seq_no_.fetch_add(1, std::memory_order_relaxed),
            make_simulation(false),
            result,
            *pool);
    }

    void submit_eth_call_to_pool(
        monad_chain_config const chain_config, Transaction const &txn,
        BlockHeader const &block_header, Address const &sender,
        uint64_t const block_number, bytes32_t const &block_id,
        monad_state_override const *const overrides,
        void (*complete)(monad_executor_result *, void *user), void *const user,
        monad_tracer_config const tracer_config,
        size_t const call_tracer_max_size, bool const gas_specified,
        std::chrono::steady_clock::time_point const call_begin,
        uint64_t const eth_call_seq_no, Simulation const &execution_mode,
        monad_executor_result *const result, Pool &active_pool)
    {
        if (!active_pool.try_enqueue()) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(EXCEED_QUEUE_SIZE_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        active_pool.pool.submit(
            eth_call_seq_no,
            [this,
             call_begin = call_begin,
             eth_call_seq_no = eth_call_seq_no,
             chain_config = chain_config,
             orig_txn = txn,
             block_header = block_header,
             block_number = block_number,
             block_id = block_id,
             db = select_db(block_number),
             sender = sender,
             result = result,
             complete = complete,
             user = user,
             state_overrides = overrides,
             call_tracer_max_size = call_tracer_max_size,
             tracer_config = tracer_config,
             gas_specified = gas_specified,
             execution_mode = execution_mode,
             active_pool = &active_pool] {
                active_pool->queued_count.fetch_sub(
                    1, std::memory_order_relaxed);
                active_pool->executing_count.fetch_add(
                    1, std::memory_order_relaxed);
                BOOST_SCOPE_EXIT_ALL(&active_pool)
                {
                    active_pool->executing_count.fetch_sub(
                        1, std::memory_order_relaxed);
                };
                try {
                    // check for timeout
                    if (std::chrono::steady_clock::now() - call_begin >
                        active_pool->timeout) {
                        result->status_code =
                            std::to_underlying(CallStatus::Rejected);
                        result->message = strdup(TIMEOUT_ERR_MSG);
                        MONAD_ASSERT(result->message);
                        complete(result, user);
                        return;
                    }

                    auto transaction = orig_txn;

                    bool const override_with_low_gas_retry_if_oog =
                        active_pool->type == Pool::Type::low &&
                        !gas_specified &&
                        orig_txn.gas_limit > MONAD_ETH_CALL_LOW_GAS_LIMIT;

                    if (override_with_low_gas_retry_if_oog) {
                        // override with low gas limit
                        transaction.gas_limit = MONAD_ETH_CALL_LOW_GAS_LIMIT;
                    }

                    RequestChain const chain{chain_config, domain_chain_id_};

                    LazyBlockHash block_hash_buffer{db, block_number};
                    StateDb state_db{db};
                    std::vector<CallFrame> call_frames;
                    nlohmann::json state_trace;
                    std::unique_ptr<CallTracerBase> call_tracer =
                        tracer_config == CALL_TRACER
                            ? std::unique_ptr<
                                  CallTracerBase>{std::make_unique<CallTracer>(
                                  transaction,
                                  call_frames,
                                  call_tracer_max_size)}
                            : std::unique_ptr<CallTracerBase>{
                                  std::make_unique<NoopCallTracer>()};
                    auto state_tracer = [&]() -> trace::StateTracer {
                        switch (tracer_config) {
                        case NOOP_TRACER:
                        case CALL_TRACER:
                            return std::monostate{};
                        case PRESTATE_TRACER:
                            return trace::PrestateTracer{
                                state_trace, block_header.beneficiary};
                        case STATEDIFF_TRACER:
                            return trace::StateDiffTracer{state_trace};
                        case ACCESS_LIST_TRACER:
                            return trace::AccessListTracer{
                                state_trace,
                                sender,
                                block_header.beneficiary,
                                transaction.to,
                                execution_mode.private_domain()};
                        }
                        MONAD_ASSERT(false);
                    }();

                    auto const res = [&]() -> Result<vm::Result> {
                        if (chain_config == CHAIN_CONFIG_ETHEREUM_MAINNET ||
                            chain_config == CHAIN_CONFIG_HIVE_NET) {
                            EvmRevision const rev = chain->get_revision(
                                block_header.number, block_header.timestamp);
                            SWITCH_EVM_TRAITS(
                                eth_call_impl,
                                *chain,
                                transaction,
                                block_header,
                                block_number,
                                block_id,
                                sender,
                                state_db.get(),
                                vm_,
                                block_hash_buffer,
                                *state_overrides,
                                *call_tracer,
                                state_tracer,
                                execution_mode);
                            MONAD_ASSERT(false);
                        }
                        else {
                            auto const rev =
                                dynamic_cast<MonadChain const *>(chain.get())
                                    ->get_monad_revision(
                                        block_header.timestamp);
                            SWITCH_MONAD_TRAITS(
                                eth_call_impl,
                                *chain,
                                transaction,
                                block_header,
                                block_number,
                                block_id,
                                sender,
                                state_db.get(),
                                vm_,
                                block_hash_buffer,
                                *state_overrides,
                                *call_tracer,
                                state_tracer,
                                execution_mode);
                            MONAD_ASSERT(false);
                        }
                    }();

                    if (override_with_low_gas_retry_if_oog &&
                        ((res.has_value() &&
                          (res.value().status_code == CallStatus::OutOfGas ||
                           res.value().status_code == CallStatus::Revert)) ||
                         (res.has_error() &&
                          res.error() == TransactionError::
                                             IntrinsicGasGreaterThanLimit))) {
                        retry_in_high_pool(
                            chain_config,
                            orig_txn,
                            block_header,
                            sender,
                            block_number,
                            block_id,
                            state_overrides,
                            complete,
                            user,
                            tracer_config,
                            call_tracer_max_size,
                            call_begin,
                            eth_call_seq_no,
                            execution_mode,
                            result);
                        return;
                    }
                    if (MONAD_UNLIKELY(res.has_error())) {
                        result->status_code =
                            std::to_underlying(CallStatus::Rejected);
                        result->message = strdup(res.error().message().c_str());
                        MONAD_ASSERT(result->message);
                        complete(result, user);
                        return;
                    }
                    if (tracer_config == CALL_TRACER) {
                        static_cast<CallTracer const &>(*call_tracer)
                            .check_size_limit();
                    }
                    call_complete(
                        transaction,
                        res.assume_value(),
                        result,
                        complete,
                        user,
                        call_frames,
                        state_trace);
                }
                catch (MonadException const &e) {
                    result->status_code =
                        std::to_underlying(CallStatus::InternalError);
                    result->message = strdup(e.message());
                    MONAD_ASSERT(result->message);
                    complete(result, user);
                }
                catch (...) {
                    result->status_code =
                        std::to_underlying(CallStatus::InternalError);
                    result->message = strdup(UNEXPECTED_EXCEPTION_ERR_MSG);
                    MONAD_ASSERT(result->message);
                    complete(result, user);
                }
            });
    }

    void call_complete(
        Transaction const &transaction, vm::Result const &res,
        monad_executor_result *const result,
        void (*complete)(monad_executor_result *, void *user), void *const user,
        std::vector<CallFrame> const &call_frames,
        nlohmann::json const &state_trace)
    {
        result->status_code = std::to_underlying(res.status_code);
        result->gas_used =
            static_cast<int64_t>(transaction.gas_limit) - res.gas_left;
        result->gas_refund = res.gas_refund;
        if (res.output_size > 0) {
            result->output_data = new uint8_t[res.output_size];
            result->output_data_len = res.output_size;
            memcpy(
                (uint8_t *)result->output_data,
                res.output_data,
                res.output_size);
        }
        else {
            result->output_data = nullptr;
            result->output_data_len = 0;
        }

        if (!call_frames.empty()) {
            byte_string const rlp_call_frames =
                rlp::encode_call_frames(call_frames);
            result->encoded_trace = new uint8_t[rlp_call_frames.size()];
            result->encoded_trace_len = rlp_call_frames.size();
            memcpy(
                (uint8_t *)result->encoded_trace,
                rlp_call_frames.data(),
                rlp_call_frames.size());
        }
        else if (!state_trace.empty()) {
            std::vector<uint8_t> cbor_state_trace =
                nlohmann::json::to_cbor(state_trace);
            result->encoded_trace = new uint8_t[cbor_state_trace.size()];
            result->encoded_trace_len = cbor_state_trace.size();
            memcpy(
                (uint8_t *)result->encoded_trace,
                cbor_state_trace.data(),
                cbor_state_trace.size());
        }
        else {
            result->encoded_trace = nullptr;
            result->encoded_trace_len = 0;
        }
        complete(result, user);
    }

    void retry_in_high_pool(
        monad_chain_config const chain_config, Transaction const &orig_txn,
        BlockHeader const &block_header, Address const &sender,
        uint64_t const block_number, bytes32_t const &block_id,
        monad_state_override const *const overrides,
        void (*complete)(monad_executor_result *, void *user), void *const user,
        monad_tracer_config const tracer_config,
        size_t const call_tracer_max_size,
        std::chrono::steady_clock::time_point const call_begin,
        auto const eth_call_seq_no, Simulation const &execution_mode,
        monad_executor_result *const result)
    {
        // retry in high gas limit pool
        MONAD_ASSERT_THROW(
            orig_txn.gas_limit > MONAD_ETH_CALL_LOW_GAS_LIMIT,
            "retry_in_high_pool called with low gas limit");

        submit_eth_call_to_pool(
            chain_config,
            orig_txn,
            block_header,
            sender,
            block_number,
            block_id,
            overrides,
            complete,
            user,
            tracer_config,
            call_tracer_max_size,
            false /* gas_specified */,
            call_begin,
            eth_call_seq_no,
            execution_mode,
            result,
            high_gas_pool_);
    }

    void submit_eth_trace_block_or_transaction_to_pool(
        monad_chain_config const chain_config, BlockHeader const &block_header,
        uint64_t const block_number, bytes32_t const &block_id,
        bytes32_t const &parent_id, bytes32_t const &grandparent_id,
        bool const trace_transaction, uint64_t const transaction_index,
        void (*complete)(monad_executor_result *, void *user), void *const user,
        monad_tracer_config const tracer_config)
    {
        monad_executor_result *const result = new monad_executor_result();

        if (tracer_config != PRESTATE_TRACER &&
            tracer_config != STATEDIFF_TRACER) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(PRESTATE_TRACER_SUPPORT_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        if (block_number == 0) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(CANNOT_TRACE_GENESIS_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        if (db_ == nullptr) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(CANNOT_TRACE_WITHOUT_DB_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        if (!trace_block_group_.try_enqueue()) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(EXCEED_QUEUE_SIZE_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        auto const priority =
            call_seq_no_.fetch_add(1, std::memory_order_relaxed);
        trace_block_group_.group->submit(
            priority,
            [this,
             block_id = block_id,
             block_header = block_header,
             block_number = block_number,
             chain_config = chain_config,
             complete = complete,
             &db = *select_db(block_number),
             fiber_group = &trace_block_group_,
             tx_exec_group = &trace_tx_exec_group_,
             grandparent_id = grandparent_id,
             parent_id = parent_id,
             result = result,
             tracer_config = tracer_config,
             trace_transaction = trace_transaction,
             transaction_index = transaction_index,
             user = user]() {
                fiber_group->queued_count.fetch_sub(
                    1, std::memory_order_relaxed);
                fiber_group->executing_count.fetch_add(
                    1, std::memory_order_relaxed);
                BOOST_SCOPE_EXIT_ALL(&fiber_group)
                {
                    fiber_group->executing_count.fetch_sub(
                        1, std::memory_order_relaxed);
                };
                try {
                    RequestChain const chain{chain_config, domain_chain_id_};

                    // Load transactions, senders, and authorities for
                    // `block_number`.
                    auto const maybe_transactions =
                        monad::get_transactions(db, block_number, block_id);
                    MONAD_ASSERT_THROW(
                        maybe_transactions.has_value(),
                        TRANSACTIONS_CONTEXT_ERR_MSG);

                    auto const &transactions =
                        maybe_transactions.assume_value();
                    if (trace_transaction) {
                        MONAD_ASSERT_THROW(
                            transaction_index < transactions.size(),
                            TRANSACTION_OUT_OF_BOUNDS_ERR_MSG);
                    }

                    auto const &[senders, authorities] =
                        recover_senders_and_authorities(transactions);

                    auto const senders_and_authorities =
                        combine_senders_and_authorities(senders, authorities);

                    // Load parent and grandparent senders and authorities
                    std::optional<
                        ankerl::unordered_dense::segmented_set<Address>>
                        parent_senders_and_authorities;
                    std::optional<
                        ankerl::unordered_dense::segmented_set<Address>>
                        grandparent_senders_and_authorities;

                    if (MONAD_LIKELY(block_number > 1)) {
                        auto const parent_transactions =
                            monad::get_transactions(
                                db, block_number - 1, parent_id);
                        MONAD_ASSERT_THROW(
                            parent_transactions.has_value(),
                            PARENT_TRANSACTIONS_CONTEXT_ERR_MSG);
                        auto const &[parent_senders, parent_authorities] =
                            recover_senders_and_authorities(
                                parent_transactions.assume_value());
                        parent_senders_and_authorities =
                            combine_senders_and_authorities(
                                parent_senders, parent_authorities);
                    }
                    if (MONAD_LIKELY(block_number > 2)) {
                        auto const grandparent_transactions =
                            monad::get_transactions(
                                db, block_number - 2, grandparent_id);
                        MONAD_ASSERT_THROW(
                            grandparent_transactions.has_value(),
                            GRANDPARENT_TRANSACTIONS_CONTEXT_ERR_MSG);
                        auto const
                            &[grandparent_senders, grandparent_authorities] =
                                recover_senders_and_authorities(
                                    grandparent_transactions.assume_value());
                        grandparent_senders_and_authorities =
                            combine_senders_and_authorities(
                                grandparent_senders, grandparent_authorities);
                    }

                    // Set db to parent block state
                    TrieRODb tdb{db};
                    tdb.set_block_and_prefix(block_number - 1, parent_id);
                    BlockState block_state{tdb, vm_};
                    LazyBlockHash block_hash_buffer{&db, block_number};

                    auto const res = [&]() -> Result<nlohmann::json> {
                        if (chain_config == CHAIN_CONFIG_ETHEREUM_MAINNET ||
                            chain_config == CHAIN_CONFIG_HIVE_NET) {
                            EvmRevision const rev = chain->get_revision(
                                block_header.number, block_header.timestamp);
                            SWITCH_EVM_TRAITS(
                                eth_trace_block_or_transaction_impl,
                                *chain,
                                grandparent_senders_and_authorities
                                    ? *grandparent_senders_and_authorities
                                    : empty_senders_and_authorities,
                                parent_senders_and_authorities
                                    ? *parent_senders_and_authorities
                                    : empty_senders_and_authorities,
                                senders_and_authorities,
                                senders,
                                authorities,
                                block_header,
                                transactions,
                                trace_transaction,
                                transaction_index,
                                block_state,
                                block_hash_buffer,
                                *tx_exec_group->group,
                                tracer_config,
                                chain_kind());
                            MONAD_ASSERT(false);
                        }
                        else {
                            auto const rev =
                                dynamic_cast<MonadChain const *>(chain.get())
                                    ->get_monad_revision(
                                        block_header.timestamp);
                            // NOLINTBEGIN(clang-analyzer-core.CallAndMessage)
                            SWITCH_MONAD_TRAITS(
                                eth_trace_block_or_transaction_impl,
                                *chain,
                                grandparent_senders_and_authorities
                                    ? *grandparent_senders_and_authorities
                                    : empty_senders_and_authorities,
                                parent_senders_and_authorities
                                    ? *parent_senders_and_authorities
                                    : empty_senders_and_authorities,
                                senders_and_authorities,
                                senders,
                                authorities,
                                block_header,
                                transactions,
                                trace_transaction,
                                transaction_index,
                                block_state,
                                block_hash_buffer,
                                *tx_exec_group->group,
                                tracer_config,
                                chain_kind());
                            // NOLINTEND(clang-analyzer-core.CallAndMessage)
                            MONAD_ASSERT(false);
                        }
                    }();

                    if (MONAD_UNLIKELY(res.has_error())) {
                        result->status_code =
                            std::to_underlying(CallStatus::Rejected);
                        result->message = strdup(res.error().message().c_str());
                        MONAD_ASSERT(result->message);
                        complete(result, user);
                        return;
                    }

                    nlohmann::json const &trace = res.assume_value();
                    if (trace.empty()) {
                        result->encoded_trace = nullptr;
                        result->encoded_trace_len = 0;
                    }
                    else {
                        std::vector<uint8_t> cbor_state_trace =
                            nlohmann::json::to_cbor(trace);
                        result->encoded_trace =
                            new uint8_t[cbor_state_trace.size()];
                        result->encoded_trace_len = cbor_state_trace.size();
                        memcpy(
                            (uint8_t *)result->encoded_trace,
                            cbor_state_trace.data(),
                            cbor_state_trace.size());
                    }

                    complete(result, user);
                }
                catch (MonadException const &e) {
                    result->status_code =
                        std::to_underlying(CallStatus::InternalError);
                    result->message = strdup(e.message());
                    MONAD_ASSERT(result->message);
                    complete(result, user);
                }
                catch (...) {
                    result->status_code =
                        std::to_underlying(CallStatus::InternalError);
                    result->message = strdup(UNEXPECTED_EXCEPTION_ERR_MSG);
                    MONAD_ASSERT(result->message);
                    complete(result, user);
                }
            });
    }

    void submit_eth_simulate_to_pool(
        monad_eth_simulate_config const *const config,
        std::vector<std::vector<Transaction>> calls,
        std::vector<std::vector<Address>> senders,
        struct monad_state_override_vec const *const state_overrides,
        struct monad_block_override_vec const *const block_overrides,
        BlockHeader const &block_header, uint64_t const block_number,
        bytes32_t const &block_id, bytes32_t const &grandparent_id,
        void (*complete)(monad_executor_result *, void *user), void *const user)
    {
        monad_executor_result *const result = new monad_executor_result();

        if (domain_chain_id_.has_value()) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(PRIVATE_DOMAIN_UNSUPPORTED_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        if (!trace_block_group_.try_enqueue()) {
            result->status_code = std::to_underlying(CallStatus::Rejected);
            result->message = strdup(ETH_SIMULATE_EXCEED_QUEUE_SIZE_ERR_MSG);
            MONAD_ASSERT(result->message);
            complete(result, user);
            return;
        }

        auto const priority =
            call_seq_no_.fetch_add(1, std::memory_order_relaxed);
        trace_block_group_.group->submit(
            priority,
            [calls = std::move(calls),
             senders = std::move(senders),
             state_overrides = state_overrides,
             block_overrides = block_overrides,
             block_header = block_header,
             base_block_number = block_number,
             block_id = block_id,
             grandparent_id = grandparent_id,
             config = *config,
             db = select_db(block_number),
             execution_mode = make_simulation(config->validation),
             fiber_group = &trace_block_group_,
             tx_exec_group = &trace_tx_exec_group_,
             &vm = vm_,
             complete = complete,
             result = result,
             user = user]() {
                // Do the fiber accounting immediately, so we are free to exit
                // along any path
                fiber_group->queued_count.fetch_sub(
                    1, std::memory_order_relaxed);
                fiber_group->executing_count.fetch_add(
                    1, std::memory_order_relaxed);
                BOOST_SCOPE_EXIT_ALL(&fiber_group)
                {
                    fiber_group->executing_count.fetch_sub(
                        1, std::memory_order_relaxed);
                };

                // Create the execution event recorder, if we have an event
                // ring to record to
                std::optional<ExecutionEventRecorder> opt_event_recorder;
                if (config.event_record_opts.exec_event_ring != nullptr) {
                    auto ex_recorder = ExecutionEventRecorder::from_event_ring(
                        config.event_record_opts.exec_event_ring);
                    if (!ex_recorder) {
                        result->status_code =
                            std::to_underlying(CallStatus::InternalError);
                        std::string const error = std::format(
                            "error constructing event recorder: {}",
                            std::error_condition{ex_recorder.error()}
                                .message());
                        result->message = strdup(error.c_str());
                        MONAD_ASSERT(result->message);
                        complete(result, user);
                        return;
                    }
                    opt_event_recorder = std::move(*ex_recorder);
                }
                ExecutionEventRecorder *const exec_recorder =
                    opt_event_recorder ? std::addressof(*opt_event_recorder)
                                       : nullptr;

                try {
                    auto const res = [&]() -> Result<nlohmann::json> {
                        auto authorities = std::vector<
                            std::vector<std::vector<std::optional<Address>>>>(
                            calls.size());
                        for (auto block_idx = 0u; block_idx < calls.size();
                             ++block_idx) {
                            authorities[block_idx] = std::vector<
                                std::vector<std::optional<Address>>>(
                                calls[block_idx].size());
                            for (auto tx_idx = 0u;
                                 tx_idx < calls[block_idx].size();
                                 ++tx_idx) {
                                authorities[block_idx][tx_idx] =
                                    std::vector<std::optional<Address>>(
                                        calls[block_idx][tx_idx]
                                            .authorization_list.size());
                                for (auto auth_idx = 0u;
                                     auth_idx < calls[block_idx][tx_idx]
                                                    .authorization_list.size();
                                     ++auth_idx) {
                                    authorities[block_idx][tx_idx][auth_idx] =
                                        recover_authority(
                                            calls[block_idx][tx_idx]
                                                .authorization_list[auth_idx]);
                                }
                            }
                        }

                        BOOST_OUTCOME_TRY(
                            auto const chain,
                            make_eth_simulate_chain(config, block_header));

                        if (config.chain_config ==
                                CHAIN_CONFIG_ETHEREUM_MAINNET ||
                            config.chain_config == CHAIN_CONFIG_HIVE_NET) {
                            auto const rev = chain->get_revision(
                                block_header.number, block_header.timestamp);
                            SWITCH_EVM_TRAITS(
                                eth_simulate_impl,
                                *chain,
                                calls,
                                block_header,
                                base_block_number,
                                block_id,
                                grandparent_id,
                                senders,
                                authorities,
                                db,
                                vm,
                                *tx_exec_group->group,
                                *state_overrides,
                                *block_overrides,
                                config,
                                execution_mode,
                                exec_recorder);
                            MONAD_ASSERT(false);
                        }
                        else {
                            auto const rev =
                                dynamic_cast<MonadChain *>(chain.get())
                                    ->get_monad_revision(
                                        block_header.timestamp);
                            SWITCH_MONAD_TRAITS(
                                eth_simulate_impl,
                                *chain,
                                calls,
                                block_header,
                                base_block_number,
                                block_id,
                                grandparent_id,
                                senders,
                                authorities,
                                db,
                                vm,
                                *tx_exec_group->group,
                                *state_overrides,
                                *block_overrides,
                                config,
                                execution_mode,
                                exec_recorder);
                            MONAD_ASSERT(false);
                        }
                    }();

                    if (MONAD_UNLIKELY(res.has_error())) {
                        if (exec_recorder != nullptr &&
                            exec_recorder->get_block_start_seqno() != 0) {
                            (void)record_block_result(
                                exec_recorder, res.error().clone());
                        }
                        auto const error = simulation_error_info(res.error());
                        result->status_code =
                            std::to_underlying(error.status_code);
                        result->message = strdup(error.message.c_str());
                        MONAD_ASSERT(result->message);
                        complete(result, user);
                        return;
                    }
                    std::vector<uint8_t> cbor_state_trace =
                        nlohmann::json::to_cbor(res.assume_value());
                    result->encoded_trace =
                        new uint8_t[cbor_state_trace.size()];
                    result->encoded_trace_len = cbor_state_trace.size();
                    memcpy(
                        result->encoded_trace,
                        cbor_state_trace.data(),
                        cbor_state_trace.size());

                    complete(result, user);
                }
                catch (MonadException const &e) {
                    result->status_code =
                        std::to_underlying(CallStatus::InternalError);
                    result->message = strdup(e.message());
                    MONAD_ASSERT(result->message);
                    record_eth_simulate_exception(exec_recorder);
                    complete(result, user);
                }
                catch (...) {
                    result->status_code =
                        std::to_underlying(CallStatus::InternalError);
                    result->message = strdup(UNEXPECTED_EXCEPTION_ERR_MSG);
                    MONAD_ASSERT(result->message);
                    record_eth_simulate_exception(exec_recorder);
                    complete(result, user);
                }
            });
    }
};

monad_executor *monad_executor_create(
    monad_executor_pool_config const low_pool_conf,
    monad_executor_pool_config const high_pool_conf,
    monad_executor_pool_config const block_pool_conf,
    unsigned const tx_exec_num_fibers, uint64_t const node_lru_max_mem,
    char const *const dbpath, uint64_t const domain_chain_id)
{
    uint64_t const hash_seed = set_hash_seed();
    LOG_INFO("rpc: hashtable seed: {}", hash_seed);

    std::optional<std::string> triedb_path;
    if (dbpath != nullptr) {
        triedb_path.emplace(dbpath);
    }
    else {
        LOG_INFO("rpc: no database path given, executing against empty state");
    }

    MONAD_ASSERT(init_trusted_setup());

    monad_executor *const e = new monad_executor(
        low_pool_conf,
        high_pool_conf,
        block_pool_conf,
        tx_exec_num_fibers,
        node_lru_max_mem,
        triedb_path,
        domain_chain_id == 0 ? std::nullopt : std::optional{domain_chain_id});

    return e;
}

void monad_executor_destroy(monad_executor *const e)
{
    MONAD_ASSERT(e);

    delete e;
}

void monad_executor_eth_call_submit(
    monad_executor *const executor, monad_chain_config const chain_config,
    monad_byte_view const rlp_txn, monad_byte_view const rlp_header,
    monad_byte_view const rlp_sender, uint64_t const block_number,
    monad_byte_view const rlp_block_id,
    monad_state_override const *const overrides,
    void (*complete)(monad_executor_result *result, void *user),
    void *const user, monad_tracer_config const tracer_config,
    size_t const call_tracer_max_size, bool const gas_specified)
{
    MONAD_ASSERT(executor);

    byte_string_view rlp_tx_view{rlp_txn.data, rlp_txn.size};
    byte_string_view rlp_header_view{rlp_header.data, rlp_header.size};
    byte_string_view rlp_sender_view{rlp_sender.data, rlp_sender.size};
    byte_string_view block_id_view{rlp_block_id.data, rlp_block_id.size};

    auto const tx_result = rlp::decode_transaction(rlp_tx_view);
    MONAD_ASSERT(!tx_result.has_error());
    MONAD_ASSERT(rlp_tx_view.empty());
    auto const &tx = tx_result.value();

    auto const block_header_result = rlp::decode_block_header(rlp_header_view);
    MONAD_ASSERT(!block_header_result.has_error());
    MONAD_ASSERT(rlp_header_view.empty());
    auto const &block_header = block_header_result.value();

    auto const sender_result = rlp::decode_address(rlp_sender_view);
    MONAD_ASSERT(!sender_result.has_error());
    MONAD_ASSERT(rlp_sender_view.empty());
    auto const sender = sender_result.value();

    auto const block_id_result = rlp::decode_bytes32(block_id_view);
    MONAD_ASSERT(!block_id_result.has_error());
    MONAD_ASSERT(block_id_view.empty());
    auto const block_id = block_id_result.value();

    MONAD_ASSERT(overrides);

    executor->execute_eth_call(
        chain_config,
        tx,
        block_header,
        sender,
        block_number,
        block_id,
        overrides,
        complete,
        user,
        tracer_config,
        call_tracer_max_size,
        gas_specified);
}

struct monad_executor_state monad_executor_get_state(monad_executor *const e)
{
    MONAD_ASSERT(e);
    return monad_executor_state{
        .low_gas_pool_state = e->low_gas_pool_.get_state(),
        .high_gas_pool_state = e->high_gas_pool_.get_state(),
        .trace_block_pool_state = e->trace_block_group_.get_state(),
    };
}

void monad_executor_run_transactions(
    struct monad_executor *const executor,
    enum monad_chain_config const chain_config,
    struct monad_byte_view const rlp_header, uint64_t const block_number,
    struct monad_byte_view const rlp_block_id,
    struct monad_byte_view const rlp_parent_block_id,
    struct monad_byte_view const rlp_grandparent_block_id,
    int64_t const transaction_index,
    void (*complete)(monad_executor_result *, void *user), void *const user,
    enum monad_tracer_config const tracer_config)
{
    MONAD_ASSERT(executor);

    byte_string_view rlp_header_view{rlp_header.data, rlp_header.size};
    byte_string_view block_id_view{rlp_block_id.data, rlp_block_id.size};
    byte_string_view parent_id_view{
        rlp_parent_block_id.data, rlp_parent_block_id.size};
    byte_string_view grandparent_id_view{
        rlp_grandparent_block_id.data, rlp_grandparent_block_id.size};

    auto const block_header_result = rlp::decode_block_header(rlp_header_view);
    MONAD_ASSERT(!block_header_result.has_error());
    MONAD_ASSERT(rlp_header_view.empty());
    auto const &block_header = block_header_result.value();

    auto const block_id_result = rlp::decode_bytes32(block_id_view);
    MONAD_ASSERT(!block_id_result.has_error());
    MONAD_ASSERT(block_id_view.empty());
    auto const block_id = block_id_result.value();

    auto const parent_id_result = rlp::decode_bytes32(parent_id_view);
    MONAD_ASSERT(!parent_id_result.has_error());
    MONAD_ASSERT(parent_id_view.empty());
    auto const parent_id = parent_id_result.value();

    auto const grandparent_id = [&]() {
        if (grandparent_id_view.size() == 0) {
            return bytes32_t{};
        }
        auto const grandparent_id_result =
            rlp::decode_bytes32(grandparent_id_view);
        MONAD_ASSERT(!grandparent_id_result.has_error());
        MONAD_ASSERT(grandparent_id_view.empty());
        return grandparent_id_result.value();
    }();

    executor->submit_eth_trace_block_or_transaction_to_pool(
        chain_config,
        block_header,
        block_number,
        block_id,
        parent_id,
        grandparent_id,
        transaction_index >= 0,
        static_cast<uint64_t>(transaction_index),
        complete,
        user,
        tracer_config);
}

namespace
{
    template <auto Decoder>
    using decoder_value_t = typename decltype(Decoder(
        std::declval<byte_string_view &>()))::value_type;

    Result<Transaction> decode_eth_simulate_transaction(byte_string_view &input)
    {
        if (MONAD_UNLIKELY(input.empty())) {
            return rlp::DecodeError::InputTooShort;
        }

        // Legacy transactions may be encoded directly as an RLP list item.
        if (input[0] >= 0xc0) {
            return rlp::decode_transaction(input);
        }

        // Typed transactions are RLP strings that wrap the raw envelope. We
        // also accept legacy envelopes wrapped as RLP strings for compatibility
        // with existing callers.
        BOOST_OUTCOME_TRY(auto tx_payload, rlp::parse_string_metadata(input));
        BOOST_OUTCOME_TRY(auto tx, rlp::decode_transaction(tx_payload));
        if (MONAD_UNLIKELY(!tx_payload.empty())) {
            return rlp::DecodeError::InputTooLong;
        }

        return tx;
    }

    template <auto Decoder>
    auto decode_nested_items(byte_string_view &input)
        -> Result<std::vector<std::vector<decoder_value_t<Decoder>>>>
    {
        using Item = decoder_value_t<Decoder>;
        auto ret = std::vector<std::vector<Item>>{};

        BOOST_OUTCOME_TRY(auto outer_payload, rlp::parse_list_metadata(input));
        while (!outer_payload.empty()) {
            ret.emplace_back();

            BOOST_OUTCOME_TRY(
                auto inner_payload, rlp::parse_list_metadata(outer_payload));

            while (!inner_payload.empty()) {
                BOOST_OUTCOME_TRY(Item item, Decoder(inner_payload)); // NOLINT
                ret.back().emplace_back(std::move(item));
            }
        }

        return ret;
    }
}

void monad_executor_eth_simulate_submit(
    struct monad_executor *executor,
    struct monad_eth_simulate_config const *const config,
    struct monad_byte_view const rlp_senders,
    struct monad_byte_view const rlp_calls, uint64_t block_number,
    struct monad_byte_view const rlp_header,
    struct monad_byte_view const rlp_block_id,
    struct monad_byte_view const rlp_grandparent_block_id,
    struct monad_state_override_vec const *const state_overrides,
    struct monad_block_override_vec const *const block_overrides,
    void (*complete)(monad_executor_result *, void *user), void *user)
{

    MONAD_ASSERT(executor);
    MONAD_ASSERT(config);
    MONAD_ASSERT(rlp_senders.data);
    MONAD_ASSERT(rlp_calls.data);
    MONAD_ASSERT(rlp_header.data);
    MONAD_ASSERT(rlp_block_id.data);
    MONAD_ASSERT(rlp_grandparent_block_id.data);
    MONAD_ASSERT(state_overrides);
    MONAD_ASSERT(block_overrides);

    byte_string_view rlp_senders_view{rlp_senders.data, rlp_senders.size};
    auto const maybe_senders =
        decode_nested_items<rlp::decode_address>(rlp_senders_view);
    MONAD_ASSERT(maybe_senders.has_value());
    auto const &senders = maybe_senders.assume_value();

    byte_string_view rlp_calls_view{rlp_calls.data, rlp_calls.size};
    auto const maybe_txns =
        decode_nested_items<decode_eth_simulate_transaction>(rlp_calls_view);
    MONAD_ASSERT(maybe_txns.has_value());
    auto const &txns = maybe_txns.assume_value();

    MONAD_ASSERT(senders.size() == txns.size());
    MONAD_ASSERT(state_overrides->size == txns.size());
    MONAD_ASSERT(block_overrides->size == txns.size());

    byte_string_view rlp_header_view{rlp_header.data, rlp_header.size};
    auto const block_header_result = rlp::decode_block_header(rlp_header_view);
    MONAD_ASSERT(!block_header_result.has_error());
    MONAD_ASSERT(rlp_header_view.empty());
    auto const &block_header = block_header_result.value();

    byte_string_view block_id_view{rlp_block_id.data, rlp_block_id.size};
    auto const block_id_result = rlp::decode_bytes32(block_id_view);
    MONAD_ASSERT(!block_id_result.has_error());
    MONAD_ASSERT(block_id_view.empty());
    auto const block_id = block_id_result.value();

    byte_string_view grandparent_block_id_view{
        rlp_grandparent_block_id.data, rlp_grandparent_block_id.size};
    auto const grandparent_block_id_result =
        rlp::decode_bytes32(grandparent_block_id_view);
    MONAD_ASSERT(!grandparent_block_id_result.has_error());
    MONAD_ASSERT(grandparent_block_id_view.empty());
    auto const grandparent_block_id = grandparent_block_id_result.value();

    executor->submit_eth_simulate_to_pool(
        config,
        txns,
        senders,
        state_overrides,
        block_overrides,
        block_header,
        block_number,
        block_id,
        grandparent_block_id,
        complete,
        user);
}
