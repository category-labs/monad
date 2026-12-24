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
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/monad_exception.hpp>
#include <category/core/result.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/rlp/call_frame_rlp.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/chain/monad_mainnet.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/traverse_util.hpp>
#include <category/mpt/util.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>
#include <monad/test/config.hpp>
#include <monad/test/traits_test.hpp>

#include <test_resource_data.h>

#include <secp256k1.h>
#include <secp256k1_recovery.h>

#include <boost/fiber/future/promise.hpp>

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <future>
#include <iterator>
#include <limits>
#include <memory>
#include <numeric>
#include <optional>
#include <span>
#include <stdexcept>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::test;

using db_t = TrieDb;

MONAD_TEST_NAMESPACE_BEGIN

struct SimulationTestAccess
{
    static constexpr Simulation make(bool const strict_validation)
    {
        return Simulation{strict_validation};
    }
};

MONAD_TEST_NAMESPACE_END

namespace
{
    using monad::literals::operator""_bytes;

    class ResetCallTracer final : public CallTracerBase
    {
        std::move_only_function<void()> reset_;

    public:
        explicit ResetCallTracer(std::move_only_function<void()> reset)
            : reset_{std::move(reset)}
        {
        }

        void on_enter(vm::Message const &) override {}

        void on_exit(vm::Result const &) override {}

        void on_log(Receipt::Log) override {}

        void on_self_destruct(
            Address const &, Address const &, uint256_t const &) override
        {
        }

        void on_finish(uint64_t const) override {}

        void reset() override
        {
            reset_();
        }

        std::span<CallFrame const> get_call_frames() const override
        {
            return {};
        }
    };

    auto const STRESS_TEST_CODE =
        0x5b614e206080511015603f5760006000614e206000600173aaaf5374fce5edbc8e2a8697c15331677e6ebf0b610640f16000556001608051016080526000565b60805160015500_bytes;

    template <Traits traits>
    struct StressTestCode
    {
        static constexpr size_t call_count =
            traits::eip_7825_active() ? 1'000 : 20'000;
        static constexpr uint64_t gas_limit =
            traits::eip_7825_active() ? uint64_t{1} << 24 : 250'000'000;
        byte_string const code = [] {
            auto code = STRESS_TEST_CODE;
            // The first PUSH2 sets the loop bound. Keep each CALL's original
            // 20,000-byte input so only the number of calls is reduced.
            constexpr size_t loop_bound_offset = 2;
            code[loop_bound_offset] = static_cast<uint8_t>(call_count >> 8);
            code[loop_bound_offset + 1] = static_cast<uint8_t>(call_count);
            return code;
        }();
        bytes32_t const code_hash = to_bytes(keccak256(code));
        vm::SharedIntercode const intercode = vm::make_shared_intercode(code);
    };

    void sign_stress_transaction(Transaction &transaction)
    {
        using monad::literals::operator""_bytes32;
        // Published test-only private key from the Ethereum Call50000 filler:
        // ethereum/legacytests, src/LegacyTests/Constantinople/
        // GeneralStateTestsFiller/stQuadraticComplexityTest/Call50000Filler.json
        constexpr auto secret_key =
            0x45a915e4d060149eb4365960e6a7a45f334393093061116b197e3240065ff2d8_bytes32;
        thread_local std::unique_ptr<
            secp256k1_context,
            decltype(&secp256k1_context_destroy)> const context{
            secp256k1_context_create(SECP256K1_CONTEXT_SIGN),
            &secp256k1_context_destroy};
        auto const hash =
            keccak256(rlp::encode_transaction_for_signing(transaction));
        secp256k1_ecdsa_recoverable_signature signature;
        MONAD_ASSERT(
            secp256k1_ecdsa_sign_recoverable(
                context.get(),
                &signature,
                hash.bytes,
                secret_key.bytes,
                secp256k1_nonce_function_rfc6979,
                nullptr) == 1);
        uint8_t compact_signature[64];
        int recovery_id = 0;
        MONAD_ASSERT(
            secp256k1_ecdsa_recoverable_signature_serialize_compact(
                context.get(), compact_signature, &recovery_id, &signature) ==
            1);
        transaction.sc.signature = Secp256k1Signature{
            .r = load_be_unsafe<uint256_t>(compact_signature),
            .s = load_be_unsafe<uint256_t>(compact_signature + 32),
            .y_parity = static_cast<uint8_t>(recovery_id)};
    }

    auto const REFUND_TEST_CODE =
        0x6000600155600060025560006003556000600455600060055500_bytes;
    auto const REFUND_TEST_CODE_HASH = to_bytes(keccak256(REFUND_TEST_CODE));
    auto const REFUND_TEST_ICODE = vm::make_shared_intercode(REFUND_TEST_CODE);

    // EIP-7002/7251 system contract stub (just the STOP opcode).
    // Deployed at the two predeploy addresses so that execute_block's
    // process_requests path works for Prague+ traits.
    auto const SYSTEM_STUB_CODE = 0x00_bytes;
    auto const SYSTEM_STUB_CODE_HASH = to_bytes(keccak256(SYSTEM_STUB_CODE));
    auto const SYSTEM_STUB_ICODE = vm::make_shared_intercode(SYSTEM_STUB_CODE);

    constexpr auto WITHDRAWAL_REQUEST_ADDRESS =
        0x00000961ef480eb55e80d19ad83579a64c007002_address;
    constexpr auto CONSOLIDATION_REQUEST_ADDRESS =
        0x0000bbddc7ce488642fb579f8b00f3a590007251_address;

    // sha256("") - requests_hash when all system call outputs are empty.
    constexpr auto EMPTY_REQUESTS_HASH =
        0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855_bytes32;

    ///////////////////////////////////////////
    // DB Getters
    ///////////////////////////////////////////
    std::vector<CallFrame> read_call_frame(
        mpt::Node::SharedPtr const root, mpt::Db &db,
        uint64_t const block_number, uint64_t const txn_idx)
    {
        using namespace mpt;

        using KeyedChunk = std::pair<Nibbles, byte_string>;

        Nibbles const min = mpt::concat(
            FINALIZED_NIBBLE,
            CALL_FRAME_NIBBLE,
            NibblesView{serialize_as_big_endian<sizeof(uint32_t)>(txn_idx)});
        Nibbles const max = mpt::concat(
            FINALIZED_NIBBLE,
            CALL_FRAME_NIBBLE,
            NibblesView{
                serialize_as_big_endian<sizeof(uint32_t)>(txn_idx + 1)});

        std::vector<KeyedChunk> chunks;
        RangedGetMachine machine{
            min,
            max,
            [&chunks](NibblesView const path, byte_string_view const value) {
                chunks.emplace_back(path, value);
            }};
        db.traverse(root, machine, block_number);
        MONAD_ASSERT(!chunks.empty());

        std::sort(
            chunks.begin(),
            chunks.end(),
            [](KeyedChunk const &c, KeyedChunk const &c2) {
                return c.first < NibblesView{c2.first};
            });

        byte_string const call_frames_encoded = std::accumulate(
            std::make_move_iterator(chunks.begin()),
            std::make_move_iterator(chunks.end()),
            byte_string{},
            [](byte_string acc, KeyedChunk chunk) {
                return std::move(acc) + std::move(chunk.second);
            });

        byte_string_view view{call_frames_encoded};
        auto const call_frame = rlp::decode_call_frames(view);
        MONAD_ASSERT(!call_frame.has_error());
        MONAD_ASSERT(view.empty());
        return call_frame.value();
    }
}

// test referenced from
// https://github.com/ethereum/tests/blob/develop/BlockchainTests/GeneralStateTests/stQuadraticComplexityTest/Call50000.json
// Run 20,000 calls normally, or 1,000 under Osaka's per-transaction gas cap.
TYPED_TEST(TraitsTest, call_frames_stress_test)
{
    using Stress = StressTestCode<typename TestFixture::Trait>;
    Stress const stress;

    using monad::literals::operator""_bytes;

    static constexpr auto from{
        0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    static constexpr auto to{
        0xbbbf5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    static constexpr auto ca{
        0xaaaf5374fce5edbc8e2a8697c15331677e6ebf0b_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};

    vm::VM vm;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0xffffffffffffffffffffffffffffffff_u256,
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}},
             {to,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0x0fffffffffffff,
                           .code_hash = stress.code_hash}}}},
             {ca,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 0x1b58, .code_hash = NULL_HASH}}}},
             {WITHDRAWAL_REQUEST_ADDRESS,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}},
             {CONSOLIDATION_REQUEST_ADDRESS,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0,
                           .code_hash = SYSTEM_STUB_CODE_HASH}}}}}),
        Code{
            {stress.code_hash, stress.intercode},
            {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
        BlockHeader{.number = 0});

    byte_string block_rlp =
        0xf90283f90219a0d2472bbb9c83b0e7615b791409c2efaccd5cb7d923741bbc44783bf0d063f5b6a01dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d4934794b94f5374fce5edbc8e2a8697c15331677e6ebf0ba0644bb1009c2332d1532062fe9c28cae87169ccaab2624aa0cfb4f0a0e59ac3aaa0cc2a2a77bb0d7a07b12d7e1d13b9f5dfff4f4bc53052b126e318f8b27b7ab8f9a027408083641cf20cfde86cd87cd57bf10c741d7553352ca96118e31ab8ceb9ceb901000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080018433428f00840ee6b2808203e800a000000000000000000000000000000000000000000000000000000000000200008800000000000000000aa056e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421f863f861800a840ee6b28094bbbf5374fce5edbc8e2a8697c15331677e6ebf0b0a801ba0462186579a4be0ad8a63224059a11693b4c0684b9939f6c2394d1fbe045275f2a059d73f99e037295a5f8c0e656acdb5c8b9acd28ec73c320c277df61f2e2d54f9c0c0_bytes;
    byte_string_view block_rlp_view{block_rlp};
    auto block = rlp::decode_block(block_rlp_view);
    ASSERT_TRUE(block.has_value());
    ASSERT_EQ(block.value().transactions.size(), 1u);
    block.value().transactions.front().gas_limit = Stress::gas_limit;
    if constexpr (TestFixture::Trait::eip_7825_active()) {
        sign_stress_transaction(block.value().transactions.front());
    }
    ASSERT_EQ(recover_sender(block.value().transactions.front()), from);
    block.value().header.number =
        constants::EARLIEST_SUPPORTED_ETH_BLOCK_NUMBER;
    block_rlp = rlp::encode_block(block.value());

    if constexpr (TestFixture::Trait::eip_7685_active()) {
        block.value().header.requests_hash = EMPTY_REQUESTS_HASH;
    }

    if constexpr (TestFixture::Trait::eip_7928_active()) {
        block.value().header.block_access_list_hash = bytes32_t{};
    }

    if constexpr (TestFixture::Trait::eip_7843_active()) {
        block.value().header.block_access_list_hash = bytes32_t{};
        block.value().header.slot_number = 0;
    }

    BlockHashBufferFinalized block_hash_buffer;
    block_hash_buffer.set(
        block.value().header.number - 1, block.value().header.parent_hash);

    BlockState bs(tdb, vm);
    BlockMetrics metrics;

    fiber::PriorityPool pool{1, 1};

    auto const recovered_senders =
        recover_senders(block.value().transactions, pool);
    std::vector<Address> senders(block.value().transactions.size());
    for (unsigned i = 0; i < recovered_senders.size(); ++i) {
        MONAD_ASSERT(recovered_senders[i].has_value());
        senders[i] = recovered_senders[i].value();
    }
    auto const recovered_authorities =
        recover_authorities(block.value().transactions, pool);
    std::vector<std::vector<CallFrame>> call_frames(
        block.value().transactions.size());
    std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
    std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
    trace::StateTracer system_call_state_tracer{std::monostate{}};
    for (size_t i = 0; i < block.value().transactions.size(); ++i) {
        call_tracers.emplace_back(std::make_unique<CallTracer>(
            block.value().transactions[i], call_frames[i]));
        state_tracers.emplace_back(
            std::make_unique<trace::StateTracer>(std::monostate{}));
    }

    auto const senders_and_authorities =
        combine_senders_and_authorities(senders, recovered_authorities);

    ChainContext<typename TestFixture::Trait> chain_ctx = [&] {
        auto const empty =
            ChainContext<typename TestFixture::Trait>::debug_empty();

        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return ChainContext<typename TestFixture::Trait>{
                .grandparent_senders_and_authorities =
                    empty.grandparent_senders_and_authorities,
                .parent_senders_and_authorities =
                    empty.parent_senders_and_authorities,
                .senders_and_authorities = senders_and_authorities,
                .senders = senders,
                .authorities = recovered_authorities};
        }
        else {
            return empty;
        }
    }();

    auto execute = [&](Chain const &chain) -> Result<std::vector<Receipt>> {
        return execute_block<typename TestFixture::Trait>(
            chain,
            block.value(),
            senders,
            recovered_authorities,
            bs,
            block_hash_buffer,
            pool.fiber_group(),
            metrics,
            call_tracers,
            state_tracers,
            system_call_state_tracer,
            chain_ctx,
            /*exec_recorder=*/nullptr);
    };

    auto const receipts = [&] {
        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return execute(MonadMainnet{});
        }
        else {
            return execute(EthereumMainnet{});
        }
    }();
    ASSERT_TRUE(receipts.has_value());
    ASSERT_EQ(receipts.value().size(), 1u);
    EXPECT_EQ(receipts.value().front().status, 1u);
    EXPECT_LE(receipts.value().front().gas_used, Stress::gas_limit);

    bs.log_debug();

    auto const &transactions = block.value().transactions;
    BlockHeader const header{.number = 1};
    bytes32_t const block_id{header.number};
    auto [state, code, _] = std::move(bs).release();
    commit_simple(
        tdb,
        *state,
        code,
        block_id,
        header,
        receipts.value(),
        call_frames,
        senders,
        transactions);
    tdb.finalize(1, block_id);
    tdb.set_block_and_prefix(1);

    auto const actual_call_frames =
        read_call_frame(tdb.get_root(), db, tdb.get_block_number(), 0);

    EXPECT_EQ(actual_call_frames.size(), Stress::call_count + 1);
}

// This test is based on the test `TraitsTest.call_frames_stress_test`
TYPED_TEST(TraitsTest, assertion_exception)
{
    using Stress = StressTestCode<typename TestFixture::Trait>;
    Stress const stress;

    using monad::literals::operator""_bytes;

    static constexpr auto from{
        0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    static constexpr auto to{
        0xbbbf5374fce5edbc8e2a8697c15331677e6ebf0b_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};

    vm::VM vm;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}},
             {to,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = std::numeric_limits<uint256_t>::max(),
                           .code_hash = stress.code_hash}}}},
             {WITHDRAWAL_REQUEST_ADDRESS,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}},
             {CONSOLIDATION_REQUEST_ADDRESS,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0,
                           .code_hash = SYSTEM_STUB_CODE_HASH}}}}}),
        Code{
            {stress.code_hash, stress.intercode},
            {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
        BlockHeader{.number = 0});

    byte_string block_rlp =
        0xf90283f90219a0d2472bbb9c83b0e7615b791409c2efaccd5cb7d923741bbc44783bf0d063f5b6a01dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d4934794b94f5374fce5edbc8e2a8697c15331677e6ebf0ba0644bb1009c2332d1532062fe9c28cae87169ccaab2624aa0cfb4f0a0e59ac3aaa0cc2a2a77bb0d7a07b12d7e1d13b9f5dfff4f4bc53052b126e318f8b27b7ab8f9a027408083641cf20cfde86cd87cd57bf10c741d7553352ca96118e31ab8ceb9ceb901000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080018433428f00840ee6b2808203e800a000000000000000000000000000000000000000000000000000000000000200008800000000000000000aa056e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421f863f861800a840ee6b28094bbbf5374fce5edbc8e2a8697c15331677e6ebf0b0a801ba0462186579a4be0ad8a63224059a11693b4c0684b9939f6c2394d1fbe045275f2a059d73f99e037295a5f8c0e656acdb5c8b9acd28ec73c320c277df61f2e2d54f9c0c0_bytes;
    byte_string_view block_rlp_view{block_rlp};
    auto block = rlp::decode_block(block_rlp_view);
    ASSERT_TRUE(block.has_value());
    ASSERT_EQ(block.value().transactions.size(), 1u);
    block.value().transactions.front().gas_limit = Stress::gas_limit;
    if constexpr (TestFixture::Trait::eip_7825_active()) {
        sign_stress_transaction(block.value().transactions.front());
    }
    ASSERT_EQ(recover_sender(block.value().transactions.front()), from);
    block.value().header.number =
        constants::EARLIEST_SUPPORTED_ETH_BLOCK_NUMBER;
    block_rlp = rlp::encode_block(block.value());

    if constexpr (TestFixture::Trait::eip_7685_active()) {
        block.value().header.requests_hash = EMPTY_REQUESTS_HASH;
    }

    if constexpr (TestFixture::Trait::eip_7928_active()) {
        block.value().header.block_access_list_hash = bytes32_t{};
    }

    if constexpr (TestFixture::Trait::eip_7843_active()) {
        block.value().header.block_access_list_hash = bytes32_t{};
        block.value().header.slot_number = 0;
    }

    BlockHashBufferFinalized block_hash_buffer;
    block_hash_buffer.set(
        block.value().header.number - 1, block.value().header.parent_hash);

    BlockState bs(tdb, vm);
    BlockMetrics metrics;

    fiber::PriorityPool pool{1, 1};

    auto const recovered_senders =
        recover_senders(block.value().transactions, pool);
    std::vector<Address> senders(block.value().transactions.size());
    for (unsigned i = 0; i < recovered_senders.size(); ++i) {
        MONAD_ASSERT(recovered_senders[i].has_value());
        senders[i] = recovered_senders[i].value();
    }
    auto const recovered_authorities =
        recover_authorities(block.value().transactions, pool);
    std::vector<std::vector<CallFrame>> call_frames(
        block.value().transactions.size());
    std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
    std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
    trace::StateTracer system_call_state_tracer{std::monostate{}};
    for (size_t i = 0; i < block.value().transactions.size(); ++i) {
        call_tracers.emplace_back(std::make_unique<CallTracer>(
            block.value().transactions[i], call_frames[i]));
        state_tracers.emplace_back(
            std::make_unique<trace::StateTracer>(std::monostate{}));
    }

    auto const senders_and_authorities =
        combine_senders_and_authorities(senders, recovered_authorities);

    ChainContext<typename TestFixture::Trait> chain_ctx = [&] {
        auto const empty =
            ChainContext<typename TestFixture::Trait>::debug_empty();

        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return ChainContext<typename TestFixture::Trait>{
                .grandparent_senders_and_authorities =
                    empty.grandparent_senders_and_authorities,
                .parent_senders_and_authorities =
                    empty.parent_senders_and_authorities,
                .senders_and_authorities = senders_and_authorities,
                .senders = senders,
                .authorities = recovered_authorities};
        }
        else {
            return empty;
        }
    }();

    auto execute = [&](Chain const &chain) {
        (void)execute_block<typename TestFixture::Trait>(
            chain,
            block.value(),
            senders,
            recovered_authorities,
            bs,
            block_hash_buffer,
            pool.fiber_group(),
            metrics,
            call_tracers,
            state_tracers,
            system_call_state_tracer,
            chain_ctx,
            /*exec_recorder=*/nullptr);
    };

    try {
        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            execute(MonadMainnet{});
        }
        else {
            execute(EthereumMainnet{});
        }
        FAIL() << "expected the recipient balance to overflow";
    }
    catch (MonadException const &error) {
        EXPECT_STREQ(error.message(), "balance overflow");
    }
}

TYPED_TEST(TraitsTest, fibers_join_exception)
{
    // This test checks that fibers join before returning from
    // `execute_block_transactions`, even when the last transaction throws an
    // exception.
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState block_state{tdb, vm};
    BlockMetrics block_metrics;
    BlockHeader const header{.number = 1, .gas_limit = 42'000};
    BlockHashBufferFinalized const block_hash_buffer;
    auto const chain = [] {
        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return MonadMainnet{};
        }
        else {
            return EthereumMainnet{};
        }
    }();
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();

    Transaction const transaction{
        .sc = {.signature = {.r = 1, .s = 2}},
        .gas_limit = 21'000,
        .to = 0xbbbf5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    std::vector<Transaction> transactions(2, transaction);
    transactions[1].nonce = 1;
    std::vector<Address> const senders(
        2, 0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address);
    std::vector<std::vector<std::optional<Address>>> const authorities(2);

    // We abuse the call tracer to control the execution order of fibers. We do
    // so by making the first transaction wait until the second transaction has
    // failed.
    boost::fibers::promise<void> unblock_first;
    boost::fibers::promise<void> last_transaction_failed;
    auto const last_transaction_failed_future =
        last_transaction_failed.get_future();
    std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
    call_tracers.emplace_back(std::make_unique<ResetCallTracer>(
        [future = unblock_first.get_future()] mutable { future.wait(); }));
    call_tracers.emplace_back(std::make_unique<ResetCallTracer>([&] {
        last_transaction_failed.set_value();
        throw std::runtime_error{"tracer reset failed"};
    }));
    std::vector<std::unique_ptr<trace::StateTracer>> state_tracers(2);
    for (auto &tracer : state_tracers) {
        tracer = std::make_unique<trace::StateTracer>(std::monostate{});
    }

    fiber::PriorityPool pool{1, 2};
    // Run execute_block_transactions in a non-blocking context such that we can
    // control the order of execution and test the behavior of fibers joining.
    auto result = std::async(std::launch::async, [&] {
        return execute_block_transactions<typename TestFixture::Trait>(
            chain,
            header,
            transactions,
            senders,
            authorities,
            block_state,
            block_hash_buffer,
            pool.fiber_group(),
            block_metrics,
            call_tracers,
            state_tracers,
            chain_ctx,
            nullptr);
    });

    // Wait on the second transaction to fail.
    last_transaction_failed_future.wait();
    // Check that execute_block_transactions is still running.
    EXPECT_EQ(
        result.wait_for(std::chrono::milliseconds{100}),
        std::future_status::timeout);
    // Now unblock the first transaction so that it can complete.
    unblock_first.set_value();
    EXPECT_THROW((void)result.get(), std::runtime_error);
}

TYPED_TEST(TraitsTest, non_last_transaction_exception)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState block_state{tdb, vm};
    BlockMetrics block_metrics;
    BlockHeader const header{.number = 1, .gas_limit = 42'000};
    BlockHashBufferFinalized const block_hash_buffer;
    auto const chain = [] {
        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return MonadMainnet{};
        }
        else {
            return EthereumMainnet{};
        }
    }();
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();

    Transaction const transaction{
        .sc = {.signature = {.r = 1, .s = 2}},
        .gas_limit = 21'000,
        .to = 0xbbbf5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    std::vector<Transaction> transactions(2, transaction);
    transactions[1].gas_limit = 0;
    std::vector<Address> const senders(
        2, 0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address);
    std::vector<std::vector<std::optional<Address>>> const authorities(2);

    std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
    call_tracers.emplace_back(std::make_unique<ResetCallTracer>(
        [] { throw std::runtime_error{"tracer reset failed"}; }));
    call_tracers.emplace_back(std::make_unique<ResetCallTracer>([] {}));
    std::vector<std::unique_ptr<trace::StateTracer>> state_tracers(2);
    for (auto &tracer : state_tracers) {
        tracer = std::make_unique<trace::StateTracer>(std::monostate{});
    }

    fiber::PriorityPool pool{1, 2};
    EXPECT_THROW(
        (void)execute_block_transactions<typename TestFixture::Trait>(
            chain,
            header,
            transactions,
            senders,
            authorities,
            block_state,
            block_hash_buffer,
            pool.fiber_group(),
            block_metrics,
            call_tracers,
            state_tracers,
            chain_ctx,
            nullptr),
        std::runtime_error);
}

// test referenced from :
// https://github.com/ethereum/tests/blob/v10.0/BlockchainTests/GeneralStateTests/stRefundTest/refund50_1.json
TYPED_TEST(TraitsTest, call_frames_refund)
{
    using monad::literals::operator""_bytes;

    static constexpr auto from{
        0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    static constexpr auto to{
        0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba_address};
    static constexpr auto ca{
        0x095e7baea6a6c7c4c2dfeb977efac326af552d87_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};

    vm::VM vm;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0x989680,
                           .code_hash = NULL_HASH,
                           .nonce = 0x0}}}},
             {to,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0x0,
                           .code_hash = NULL_HASH,
                           .nonce = 0x01}}}},
             {ca,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0x1b58,
                           .code_hash = REFUND_TEST_CODE_HASH}},
                  .storage =
                      {{bytes32_t{0x01}, {bytes32_t{}, bytes32_t{0x01}}},
                       {bytes32_t{0x02}, {bytes32_t{}, bytes32_t{0x01}}},
                       {bytes32_t{0x03}, {bytes32_t{}, bytes32_t{0x01}}},
                       {bytes32_t{0x04}, {bytes32_t{}, bytes32_t{0x01}}},
                       {bytes32_t{0x05}, {bytes32_t{}, bytes32_t{0x01}}}}}},
             {WITHDRAWAL_REQUEST_ADDRESS,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}},
             {CONSOLIDATION_REQUEST_ADDRESS,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 0,
                           .code_hash = SYSTEM_STUB_CODE_HASH}}}}}),
        Code{
            {REFUND_TEST_CODE_HASH, REFUND_TEST_ICODE},
            {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
        BlockHeader{.number = 0});

    byte_string block_rlp =
        0xf9025ff901f7a01e736f5755fc7023588f262b496b6cbc18aa9062d9c7a21b1c709f55ad66aad3a01dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347942adc25665018aa1fe0e6bc666dac8fc2697ff9baa096841c0823ec823fdb0b0b8ea019c8dd6691b9f335e0433d8cfe59146e8b884ca0f0f9b1e10ec75d9799e3a49da5baeeab089b431b0073fb05fa90035e830728b8a06c8ab36ec0629c97734e8ac823cdd8397de67efb76c7beb983be73dcd3c78141b90100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008302000001830f42408259e78203e800a00000000000000000000000000000000000000000000000000000000000000000880000000000000000f862f860800a830186a094095e7baea6a6c7c4c2dfeb977efac326af552d8780801ba0eac92a424c1599d71b1c116ad53800caa599233ea91907e639b7cb98fa0da3bba06be40f001771af85bfba5e6c4d579e038e6465af3f55e71b9490ab48fcfa5b1ec0_bytes;
    byte_string_view block_rlp_view{block_rlp};
    auto block = rlp::decode_block(block_rlp_view);
    block.value().header.number =
        constants::EARLIEST_SUPPORTED_ETH_BLOCK_NUMBER;
    block_rlp = rlp::encode_block(block.value());
    ASSERT_TRUE(!block.has_error());

    if constexpr (TestFixture::Trait::eip_7685_active()) {
        block.value().header.requests_hash = EMPTY_REQUESTS_HASH;
    }

    if constexpr (TestFixture::Trait::eip_7928_active()) {
        block.value().header.block_access_list_hash = bytes32_t{};
    }

    if constexpr (TestFixture::Trait::eip_7843_active()) {
        block.value().header.block_access_list_hash = bytes32_t{};
        block.value().header.slot_number = 0;
    }

    BlockHashBufferFinalized block_hash_buffer;
    block_hash_buffer.set(
        block.value().header.number - 1, block.value().header.parent_hash);

    BlockState bs(tdb, vm);
    BlockMetrics metrics;

    fiber::PriorityPool pool{1, 1};

    auto const recovered_senders =
        recover_senders(block.value().transactions, pool);
    std::vector<Address> senders(block.value().transactions.size());
    for (unsigned i = 0; i < recovered_senders.size(); ++i) {
        MONAD_ASSERT(recovered_senders[i].has_value());
        senders[i] = recovered_senders[i].value();
    }
    auto const recovered_authorities =
        recover_authorities(block.value().transactions, pool);
    std::vector<std::vector<CallFrame>> call_frames(
        block.value().transactions.size());
    std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
    std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
    trace::StateTracer system_call_state_tracer{std::monostate{}};
    for (size_t i = 0; i < block.value().transactions.size(); ++i) {
        call_tracers.emplace_back(std::make_unique<CallTracer>(
            block.value().transactions[i], call_frames[i]));
        state_tracers.emplace_back(
            std::make_unique<trace::StateTracer>(std::monostate{}));
    }

    auto const senders_and_authorities =
        combine_senders_and_authorities(senders, recovered_authorities);

    ChainContext<typename TestFixture::Trait> chain_ctx = [&] {
        auto const empty =
            ChainContext<typename TestFixture::Trait>::debug_empty();

        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return ChainContext<typename TestFixture::Trait>{
                .grandparent_senders_and_authorities =
                    empty.grandparent_senders_and_authorities,
                .parent_senders_and_authorities =
                    empty.parent_senders_and_authorities,
                .senders_and_authorities = senders_and_authorities,
                .senders = senders,
                .authorities = recovered_authorities};
        }
        else {
            return empty;
        }
    }();

    auto execute = [&](Chain const &chain) -> Result<std::vector<Receipt>> {
        return execute_block<typename TestFixture::Trait>(
            chain,
            block.value(),
            senders,
            recovered_authorities,
            bs,
            block_hash_buffer,
            pool.fiber_group(),
            metrics,
            call_tracers,
            state_tracers,
            system_call_state_tracer,
            chain_ctx,
            /*exec_recorder=*/nullptr);
    };

    auto const receipts = [&] {
        if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
            return execute(MonadMainnet{});
        }
        else {
            return execute(EthereumMainnet{});
        }
    }();
    ASSERT_TRUE(!receipts.has_error());

    bs.log_debug();

    auto const &transactions = block.value().transactions;
    BlockHeader const header = block.value().header;
    bytes32_t const block_id{header.number};
    auto [state, code, _] = std::move(bs).release();
    commit_simple(
        tdb,
        *state,
        code,
        block_id,
        header,
        receipts.value(),
        call_frames,
        senders,
        transactions);
    tdb.finalize(1, block_id);
    tdb.set_block_and_prefix(1);

    auto const actual_call_frames =
        read_call_frame(tdb.get_root(), db, tdb.get_block_number(), 0);

    ASSERT_EQ(actual_call_frames.size(), 1);

    static constexpr auto gas_used = [] {
        if constexpr (is_evm_trait_v<typename TestFixture::Trait>) {
            if constexpr (!TestFixture::Trait::eip_3529_active()) {
                // value from
                // https://github.com/ethereum/legacytests/blob/1f581b8ccdc4c63acf5f2c5c1b155c690c32a8eb/src/LegacyTests/Constantinople/BlockchainTestsFiller/GeneralStateTests/stRefundTest/refund50_1_d0g0v0Filler.json
                // pre.0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b.balance -
                // expect[0].0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b.balance
                return static_cast<uint64_t>(0x186a0 - 0x012cb9);
            }
            else {
                // value from
                // https://github.com/ethereum/execution-specs/blob/v2.18.0rc5.dev1/tests/eest/static/state_tests/stRefundTest/refund50_1Filler.json
                // (expect[0].result.<eoa:sender:0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b>.balance
                // -
                // pre.<eoa:sender:0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b>.balance)
                // / transaction.gasPrice
                return static_cast<uint64_t>((10'000'000 - 9'631'760) / 10);
            }
        }
        else {
            if constexpr (TestFixture::Trait::charges_gas_limit()) {
                return 0x186a0;
            }
            else {
                static_assert(
                    TestFixture::Trait::evm_rev() > EvmRevision::Berlin);
                // same cost as >EvmRevision::Berlin
                return static_cast<uint64_t>((10'000'000 - 9'631'760) / 10);
            }
        }
    }();
    CallFrame const expected{
        .type = CallType::CALL,
        .flags = 0,
        .from = from,
        .to = ca,
        .value = 0,
        .gas = 0x186a0,
        .gas_used = gas_used,
        .status = CallStatus::Success,
        .depth = 0,
        .logs = std::vector<CallFrame::Log>{},
    };

    EXPECT_EQ(actual_call_frames[0], expected);
}

// The access-list prefetch reads state before any transaction is validated, so
// it must only run in live execution. In simulation, a transaction whose gas
// limit can't cover its access list must be rejected without any of its
// entries being read.
TYPED_TEST(MonadTraitsTest, access_list_prefetch_only_in_live_execution)
{
    using Trait = typename TestFixture::Trait;

    static constexpr auto sender{
        0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    static constexpr auto listed{
        0xbbbf5374fce5edbc8e2a8697c15331677e6ebf0b_address};
    std::vector<bytes32_t> const keys{bytes32_t{1}, bytes32_t{2}, bytes32_t{3}};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;

    // The listed account must exist, otherwise the prefetch skips its storage.
    commit_sequential(
        tdb,
        StateDeltas(
            {{listed,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 1, .nonce = 1}},
                  .storage = {{keys[0], {bytes32_t{}, bytes32_t{42}}}}}}}),
        Code{},
        BlockHeader{.number = 0});

    // The access list alone costs 2'400 + 3 * 1'900 gas on top of the 21'000
    // base cost, so static validation rejects the transaction.
    Block const block{
        .header = {.number = 1, .gas_limit = 1'000'000},
        .transactions = {Transaction{
            .sc = {.signature = {.r = 1, .s = 2}},
            .gas_limit = 21'000,
            .to = listed,
            .type = TransactionType::eip2930,
            .access_list = {AccessEntry{.a = listed, .keys = keys}}}}};
    std::vector<Address> const senders{sender};
    std::vector<std::vector<std::optional<Address>>> const authorities(1);
    auto const senders_and_authorities =
        combine_senders_and_authorities(senders, authorities);
    auto const &empty = ChainContext<Trait>::debug_empty();

    struct Outcome
    {
        Result<std::vector<Receipt>> result;
        BlockMetrics metrics;
        std::unique_ptr<StateDeltas> state;
    };

    auto const execute = [&](ExecutionMode const mode) {
        ChainContext<Trait> const chain_ctx{
            .grandparent_senders_and_authorities =
                empty.grandparent_senders_and_authorities,
            .parent_senders_and_authorities =
                empty.parent_senders_and_authorities,
            .senders_and_authorities = senders_and_authorities,
            .senders = senders,
            .authorities = authorities,
            .mode = mode};
        BlockState block_state{tdb, vm};
        BlockMetrics metrics;
        BlockHashBufferFinalized const block_hash_buffer;
        std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
        call_tracers.emplace_back(std::make_unique<NoopCallTracer>());
        std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
        state_tracers.emplace_back(
            std::make_unique<trace::StateTracer>(std::monostate{}));
        trace::StateTracer system_call_state_tracer{std::monostate{}};
        fiber::PriorityPool pool{1, 2};
        auto result = execute_block<Trait>(
            MonadMainnet{},
            block,
            senders,
            authorities,
            block_state,
            block_hash_buffer,
            pool.fiber_group(),
            metrics,
            call_tracers,
            state_tracers,
            system_call_state_tracer,
            chain_ctx,
            /*exec_recorder=*/nullptr);
        return Outcome{
            std::move(result), metrics, std::move(block_state).release().state};
    };

    // Live execution prefetches the account and all of its listed keys.
    auto const live = execute(ExecutionMode{});
    ASSERT_TRUE(live.result.has_error());
    EXPECT_EQ(
        live.result.error(), TransactionError::IntrinsicGasGreaterThanLimit);
    EXPECT_EQ(live.metrics.num_access_list_addrs, 1u);
    EXPECT_EQ(live.metrics.num_access_list_keys, keys.size());
    {
        StateDeltas::const_accessor it{};
        ASSERT_TRUE(live.state->find(it, listed));
        EXPECT_EQ(it->second.storage.size(), keys.size());
    }

    // Simulation reads nothing from the access list, whatever its validation
    // mode.
    for (bool const strict : {true, false}) {
        SCOPED_TRACE(strict ? "strict validation" : "relaxed validation");
        auto const simulated = execute(SimulationTestAccess::make(strict));
        ASSERT_TRUE(simulated.result.has_error());
        EXPECT_EQ(
            simulated.result.error(),
            TransactionError::IntrinsicGasGreaterThanLimit);
        EXPECT_EQ(simulated.metrics.num_access_list_addrs, 0u);
        EXPECT_EQ(simulated.metrics.num_access_list_keys, 0u);
        EXPECT_EQ(simulated.state->count(listed), 0u);
    }
}
