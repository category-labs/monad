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
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/ecrecover/impl.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/test/test_traits_state.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/chain/monad_devnet.hpp>
#include <category/execution/monad/dispatch_transaction.hpp>
#include <category/execution/monad/system_sender.hpp>
#include <category/execution/monad/validate_monad_transaction.hpp>
#include <category/execution/monad/validate_system_transaction.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>

#include <ankerl/unordered_dense.h>

#include <boost/fiber/future/future.hpp>
#include <boost/fiber/future/promise.hpp>

#include <gtest/gtest.h>

#include <secp256k1.h>
#include <secp256k1_recovery.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::literals;

namespace
{
    using traits = MonadTraits<MONAD_NEXT_FRAMES>;

    constexpr auto SENDER_KEY =
        0x0000000000000000000000000000000000000000000000000000000000000001_bytes32;
    constexpr auto OTHER_KEY =
        0x0000000000000000000000000000000000000000000000000000000000000002_bytes32;

    constexpr auto RECIPIENT =
        0x00000000000000000000000000000000000000ee_address;
    constexpr auto BENEFICIARY =
        0x00000000000000000000000000000000000000bf_address;
    constexpr auto COUNTER = 0x00000000000000000000000000000000000000c0_address;
    constexpr auto REVERTER =
        0x00000000000000000000000000000000000000c1_address;
    constexpr auto RECORDER =
        0x00000000000000000000000000000000000000c2_address;
    constexpr auto OTHER_RECORDER =
        0x00000000000000000000000000000000000000c3_address;
    constexpr auto TRANSIENT =
        0x00000000000000000000000000000000000000c4_address;

    constexpr uint256_t BASE_FEE = 1'000'000'000;
    constexpr uint64_t FRAME_GAS = 100'000;
    constexpr uint64_t WARM_ACCESS = 100;
    constexpr uint64_t COLD_ACCESS = 10'100;

    constexpr uint8_t APPROVE =
        frame_flags::APPROVE_PAYMENT | frame_flags::APPROVE_EXECUTION;

    constexpr bytes32_t SLOT_0{};
    constexpr auto SLOT_1 =
        0x0000000000000000000000000000000000000000000000000000000000000001_bytes32;

    // With no calldata, adds one to slot 0 and logs. With calldata, reverts
    // unless slot 0 is zero.
    //   CALLDATASIZE PUSH1 19 JUMPI
    //   PUSH1 0 SLOAD PUSH1 1 ADD PUSH1 0 SSTORE PUSH1 0 PUSH1 0 LOG0 STOP
    //   JUMPDEST PUSH1 0 SLOAD PUSH1 27 JUMPI STOP
    //   JUMPDEST PUSH1 0 PUSH1 0 REVERT
    auto const COUNTER_CODE =
        0x3660135760005460010160005560006000a0005b600054601b57005b60006000fd_bytes;
    // PUSH1 0 PUSH1 0 REVERT
    auto const REVERTER_CODE = 0x60006000fd_bytes;
    // ORIGIN PUSH1 0 SSTORE CALLER PUSH1 1 SSTORE
    auto const RECORDER_CODE = 0x3260005533600155_bytes;
    // Sets the slot numbered by transient slot 0, then sets transient slot 0.
    //   PUSH1 1 PUSH1 0 TLOAD SSTORE PUSH1 1 PUSH1 0 TSTORE
    auto const TRANSIENT_CODE = 0x600160005c55600160005d_bytes;

    // The recovery id followed by r and s.
    byte_string sign(bytes32_t const &digest, bytes32_t const &key)
    {
        std::unique_ptr<
            secp256k1_context,
            decltype(&secp256k1_context_destroy)> const context{
            secp256k1_context_create(SECP256K1_CONTEXT_SIGN),
            &secp256k1_context_destroy};
        secp256k1_ecdsa_recoverable_signature signature;
        MONAD_ASSERT(
            secp256k1_ecdsa_sign_recoverable(
                context.get(),
                &signature,
                digest.bytes,
                key.bytes,
                secp256k1_nonce_function_rfc6979,
                nullptr) == 1);
        byte_string out(65, 0);
        int recovery_id = 0;
        secp256k1_ecdsa_recoverable_signature_serialize_compact(
            context.get(), out.data() + 1, &recovery_id, &signature);
        out[0] = static_cast<uint8_t>(recovery_id);
        return out;
    }

    Address address_of(bytes32_t const &key)
    {
        bytes32_t const digest{1};
        auto const signature = sign(digest, key);
        Address address;
        MONAD_ASSERT(recover_address(
            address.bytes,
            digest.bytes,
            std::span<uint8_t const, 64>{signature.data() + 1, 64},
            signature[0]));
        return address;
    }

    Address const SENDER = address_of(SENDER_KEY);

    Frame verify_frame()
    {
        return Frame{
            .mode = FrameMode::Verify,
            .flags = APPROVE,
            .execution_gas_limit = FRAME_GAS};
    }

    Frame
    call_frame(FrameMode const mode, Address const &to, uint8_t const flags = 0)
    {
        return Frame{
            .mode = mode,
            .flags = flags,
            .to = to,
            .execution_gas_limit = FRAME_GAS};
    }

    Frame transfer_frame(uint256_t const &value)
    {
        auto frame = call_frame(FrameMode::Sender, RECIPIENT);
        frame.value = value;
        return frame;
    }

    Frame assert_frame()
    {
        auto frame = call_frame(FrameMode::Assert, COUNTER);
        frame.data = {0x01};
        return frame;
    }

    void sign(Transaction &tx, bytes32_t const &key = SENDER_KEY)
    {
        // The signing hash covers the length of the signature.
        tx.frame.signatures = {FrameSignature{
            .scheme = FrameSignatureScheme::Secp256k1,
            .signature = byte_string(65, 0)}};
        auto const digest =
            to_bytes(keccak256(rlp::encode_transaction_for_signing(tx)));
        tx.frame.signatures.front().signature = sign(digest, key);
    }

    // A VERIFY frame for the sender, then `body`.
    Transaction
    make_tx(std::vector<Frame> const &body, uint64_t const nonce = 0)
    {
        Transaction tx{
            .sc = {.chain_id = MonadDevnet{}.get_chain_id()},
            .nonce = nonce,
            .type = TransactionType::eip8141,
            .frame = {.sender = SENDER, .max_fee = 1_ether}};
        tx.frame.frames.push_back(verify_frame());
        tx.frame.frames.insert(tx.frame.frames.end(), body.begin(), body.end());
        sign(tx);
        return tx;
    }

    uint64_t gas_limit(Transaction const &tx)
    {
        return frame_transaction_gas<traits>(tx).value().gas_limit();
    }

    uint256_t gas_fee(Transaction const &tx)
    {
        return uint256_t{gas_limit(tx)} * BASE_FEE;
    }

    std::vector<FrameStatus> statuses(Receipt const &receipt)
    {
        std::vector<FrameStatus> result;
        for (auto const &frame : receipt.frames) {
            result.push_back(frame.status);
        }
        return result;
    }

    std::vector<uint64_t> log_counts(Receipt const &receipt)
    {
        std::vector<uint64_t> result;
        for (auto const &frame : receipt.frames) {
            result.push_back(frame.log_count);
        }
        return result;
    }

    using enum FrameStatus;
    using Statuses = std::vector<FrameStatus>;
    using LogCounts = std::vector<uint64_t>;

    // What consensus tells execution about the block and its ancestors.
    struct Senders
    {
        ankerl::unordered_dense::segmented_set<Address> ancestors{};
        std::vector<Address> senders{SENDER};
        std::vector<std::vector<std::optional<Address>>> authorities{{}};
        ankerl::unordered_dense::segmented_set<Address> current{
            combine_senders_and_authorities(senders, authorities)};

        ChainContext<traits> context() const
        {
            return {
                .grandparent_senders_and_authorities = ancestors,
                .parent_senders_and_authorities = ancestors,
                .senders_and_authorities = current,
                .senders = senders,
                .authorities = authorities};
        }
    };

    struct ExecuteFrameTransactionTest
        : public InMemoryStateTestBase
        , public ::testing::Test
    {
        BlockMetrics metrics{};
        BlockHashBufferFinalized const block_hash_buffer;
        BlockHeader header{
            .number = 1,
            .beneficiary = BENEFICIARY,
            .base_fee_per_gas = BASE_FEE};

        void SetUp() override
        {
            state.add_to_balance(SENDER, 100_ether);
            state.add_to_balance(RECIPIENT, 1);
            deploy(COUNTER, COUNTER_CODE);
            deploy(REVERTER, REVERTER_CODE);
            deploy(RECORDER, RECORDER_CODE);
            deploy(OTHER_RECORDER, RECORDER_CODE);
            deploy(TRANSIENT, TRANSIENT_CODE);
            block_state.merge(state);
        }

        void deploy(Address const &address, byte_string const &code)
        {
            state.create_contract(address);
            state.set_code(address, code);
        }

        // Applies a change to the state the next transaction sees.
        template <typename F>
        void prepare(F const change)
        {
            State next{block_state, Incarnation{0, 1}};
            change(next);
            block_state.merge(next);
        }

        Result<Receipt> execute(
            Transaction const &tx, Senders const &senders,
            CallTracerBase &call_tracer)
        {
            boost::fibers::promise<void> prev_promise;
            auto prev = prev_promise.get_future();
            prev_promise.set_value();
            trace::StateTracer state_tracer = std::monostate{};
            auto const context = senders.context();
            return dispatch_transaction<traits>(
                MonadDevnet{},
                0,
                tx,
                recover_sender(tx).value(),
                {},
                header,
                block_hash_buffer,
                block_state,
                metrics,
                prev,
                call_tracer,
                state_tracer,
                context,
                nullptr,
                false);
        }

        Result<Receipt>
        execute(Transaction const &tx, Senders const &senders = Senders{})
        {
            NoopCallTracer call_tracer;
            return execute(tx, senders, call_tracer);
        }

        Receipt run(Transaction const &tx, Senders const &senders = Senders{})
        {
            auto result = execute(tx, senders);
            MONAD_ASSERT(result.has_value());
            return std::move(result.value());
        }

        template <typename E>
        void expect_invalid(Transaction const &tx, E const error)
        {
            auto const sender_balance = balance(SENDER);
            auto const result = execute(tx);
            ASSERT_TRUE(result.has_error());
            EXPECT_EQ(result.error(), error);
            EXPECT_EQ(nonce(SENDER), 0);
            EXPECT_EQ(balance(SENDER), sender_balance);
        }

        uint256_t balance(Address const &address)
        {
            State view{block_state, Incarnation{2, 0}};
            return view.get_balance(address);
        }

        uint64_t nonce(Address const &address)
        {
            State view{block_state, Incarnation{2, 0}};
            return view.get_nonce(address);
        }

        bytes32_t storage(Address const &address, bytes32_t const &key)
        {
            State view{block_state, Incarnation{2, 0}};
            MONAD_ASSERT(view.account_exists(address));
            return view.get_storage(address, key);
        }

        uint256_t counter()
        {
            return load_be<uint256_t>(storage(COUNTER, SLOT_0));
        }
    };
}

TEST_F(ExecuteFrameTransactionTest, sender_pays_for_its_gas_limit)
{
    auto const tx = make_tx({transfer_frame(1_ether)});

    auto const receipt = run(tx);
    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(receipt.type, TransactionType::eip8141);
    EXPECT_EQ(receipt.payer, SENDER);
    EXPECT_EQ(receipt.gas_used, gas_limit(tx));
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Success}));
    EXPECT_EQ(receipt.frames[0].execution_gas_used, WARM_ACCESS);
    EXPECT_EQ(receipt.frames[1].execution_gas_used, COLD_ACCESS);
    EXPECT_TRUE(receipt.logs.empty());

    EXPECT_EQ(balance(SENDER), 100_ether - 1_ether - gas_fee(tx));
    EXPECT_EQ(balance(RECIPIENT), 1_ether + 1);
    EXPECT_EQ(balance(BENEFICIARY), 0);
    EXPECT_EQ(nonce(SENDER), 1);
}

TEST_F(ExecuteFrameTransactionTest, priority_fee)
{
    auto tx = make_tx({transfer_frame(1_ether)});
    tx.max_priority_fee_per_gas = 2 * BASE_FEE;
    sign(tx);

    run(tx);
    auto const priority_fee = 2 * gas_fee(tx);
    EXPECT_EQ(
        balance(SENDER), 100_ether - 1_ether - gas_fee(tx) - priority_fee);
    if constexpr (!traits::mip_11_active()) {
        EXPECT_EQ(balance(BENEFICIARY), priority_fee);
    }
}

// max_fee is a budget for the whole gas limit.
TEST_F(ExecuteFrameTransactionTest, max_fee)
{
    auto tx = make_tx({transfer_frame(1_ether)});
    tx.max_priority_fee_per_gas = 2 * BASE_FEE;

    tx.frame.max_fee = 2 * gas_fee(tx);
    sign(tx);
    run(tx);
    EXPECT_EQ(balance(SENDER), 100_ether - 1_ether - 2 * gas_fee(tx));
    if constexpr (!traits::mip_11_active()) {
        EXPECT_EQ(balance(BENEFICIARY), gas_fee(tx));
    }

    tx.nonce = 1;
    tx.frame.max_fee = gas_fee(tx) - 1;
    sign(tx);
    auto const result = execute(tx);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), TransactionError::MaxFeeLessThanBase);
}

TEST_F(ExecuteFrameTransactionTest, caller_and_origin)
{
    auto const receipt = run(make_tx(
        {call_frame(FrameMode::Default, RECORDER),
         call_frame(FrameMode::Sender, OTHER_RECORDER)}));
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Success, Success}));

    auto const word = [](Address const &address) {
        bytes32_t result{};
        std::copy_n(address.bytes, sizeof(Address), result.bytes + 12);
        return result;
    };
    EXPECT_EQ(storage(RECORDER, SLOT_0), word(FRAME_ENTRY_POINT));
    EXPECT_EQ(storage(RECORDER, SLOT_1), word(FRAME_ENTRY_POINT));
    EXPECT_EQ(storage(OTHER_RECORDER, SLOT_0), word(SENDER));
    EXPECT_EQ(storage(OTHER_RECORDER, SLOT_1), word(SENDER));
}

TEST_F(ExecuteFrameTransactionTest, failed_frame_undoes_only_itself)
{
    auto const tx = make_tx(
        {call_frame(FrameMode::Sender, COUNTER),
         call_frame(FrameMode::Sender, REVERTER),
         call_frame(FrameMode::Default, COUNTER)});

    auto const receipt = run(tx);
    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(
        statuses(receipt), (Statuses{Success, Success, Failure, Success}));
    EXPECT_EQ(log_counts(receipt), (LogCounts{0, 1, 0, 1}));
    EXPECT_EQ(receipt.logs.size(), 2);
    EXPECT_EQ(counter(), 2);
    EXPECT_EQ(balance(SENDER), 100_ether - gas_fee(tx));
}

TEST_F(ExecuteFrameTransactionTest, frame_out_of_gas)
{
    auto frame = call_frame(FrameMode::Sender, COUNTER);
    frame.execution_gas_limit = COLD_ACCESS - 1;
    auto other = call_frame(FrameMode::Sender, COUNTER);
    other.execution_gas_limit = COLD_ACCESS + 1'000;

    auto const receipt = run(make_tx({frame, other}));
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Failure, Failure}));
    EXPECT_EQ(receipt.frames[1].execution_gas_used, COLD_ACCESS - 1);
    EXPECT_EQ(receipt.frames[2].execution_gas_used, COLD_ACCESS + 1'000);
    EXPECT_EQ(counter(), 0);
}

// There is no separate state gas: a frame's state gas limit is more gas.
TEST_F(ExecuteFrameTransactionTest, state_gas_limit)
{
    auto frame = call_frame(FrameMode::Sender, COUNTER);
    frame.execution_gas_limit = 0;
    frame.state_gas_limit = FRAME_GAS;

    auto const receipt = run(make_tx({frame}));
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Success}));
    EXPECT_GT(receipt.frames[1].execution_gas_used, COLD_ACCESS);
    EXPECT_EQ(receipt.frames[1].state_gas_used, 0);
    EXPECT_EQ(counter(), 1);
}

TEST_F(ExecuteFrameTransactionTest, atomic_batch)
{
    auto const batched = [](Address const &to) {
        return call_frame(FrameMode::Sender, to, frame_flags::ATOMIC_BATCH);
    };

    {
        auto const receipt = run(make_tx(
            {batched(COUNTER),
             batched(COUNTER),
             call_frame(FrameMode::Sender, COUNTER)}));
        EXPECT_EQ(
            statuses(receipt), (Statuses{Success, Success, Success, Success}));
        EXPECT_EQ(log_counts(receipt), (LogCounts{0, 1, 1, 1}));
        EXPECT_EQ(counter(), 3);
    }

    // A failure undoes the frames of the batch before it and skips those
    // after it.
    {
        auto const receipt = run(make_tx(
            {call_frame(FrameMode::Sender, COUNTER),
             batched(COUNTER),
             batched(REVERTER),
             batched(COUNTER),
             call_frame(FrameMode::Sender, COUNTER),
             call_frame(FrameMode::Sender, COUNTER)},
            1));
        EXPECT_EQ(receipt.status, 1);
        EXPECT_EQ(
            statuses(receipt),
            (Statuses{
                Success,
                Success,
                Success,
                Failure,
                Skipped,
                Skipped,
                Success}));
        EXPECT_EQ(log_counts(receipt), (LogCounts{0, 1, 0, 0, 0, 0, 1}));
        EXPECT_GT(receipt.frames[2].execution_gas_used, WARM_ACCESS);
        EXPECT_EQ(receipt.frames[4].execution_gas_used, 0);
        EXPECT_EQ(receipt.logs.size(), 2);
        EXPECT_EQ(counter(), 5);
    }

    // The last frame of a batch fails.
    {
        auto const receipt = run(make_tx(
            {batched(COUNTER),
             call_frame(FrameMode::Sender, REVERTER),
             call_frame(FrameMode::Sender, COUNTER)},
            2));
        EXPECT_EQ(
            statuses(receipt), (Statuses{Success, Success, Failure, Success}));
        EXPECT_EQ(log_counts(receipt), (LogCounts{0, 0, 0, 1}));
        EXPECT_EQ(counter(), 6);
    }
}

TEST_F(ExecuteFrameTransactionTest, assert_frame)
{
    // The assertion holds while the counter is zero.
    {
        auto const receipt = run(make_tx({assert_frame()}));
        EXPECT_EQ(statuses(receipt), (Statuses{Success, Success}));
    }

    // A failed assertion undoes every frame after the VERIFY frame. The
    // transaction stays valid and paid for.
    {
        auto const tx = make_tx(
            {call_frame(FrameMode::Sender, COUNTER),
             transfer_frame(1_ether),
             assert_frame(),
             assert_frame()},
            1);
        auto const sender_balance = balance(SENDER);

        auto const receipt = run(tx);
        EXPECT_EQ(receipt.status, 1);
        EXPECT_EQ(receipt.gas_used, gas_limit(tx));
        EXPECT_EQ(
            statuses(receipt),
            (Statuses{Success, Success, Success, Failure, Skipped}));
        EXPECT_EQ(log_counts(receipt), (LogCounts{0, 0, 0, 0, 0}));
        EXPECT_GT(receipt.frames[1].execution_gas_used, COLD_ACCESS);
        EXPECT_TRUE(receipt.logs.empty());
        EXPECT_EQ(counter(), 0);
        EXPECT_EQ(balance(RECIPIENT), 1);
        EXPECT_EQ(balance(SENDER), sender_balance - gas_fee(tx));
        EXPECT_EQ(nonce(SENDER), 2);
    }

    // An ASSERT frame cannot change state.
    {
        auto const receipt = run(make_tx(
            {call_frame(FrameMode::Sender, COUNTER),
             call_frame(FrameMode::Assert, COUNTER)},
            2));
        EXPECT_EQ(statuses(receipt), (Statuses{Success, Success, Failure}));
        EXPECT_EQ(counter(), 0);
    }
}

TEST_F(ExecuteFrameTransactionTest, transient_storage_is_per_frame)
{
    auto const receipt = run(make_tx(
        {call_frame(FrameMode::Sender, TRANSIENT),
         call_frame(FrameMode::Sender, TRANSIENT)}));
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Success, Success}));
    EXPECT_EQ(storage(TRANSIENT, SLOT_0), SLOT_1);
    EXPECT_EQ(storage(TRANSIENT, SLOT_1), bytes32_t{});
}

TEST_F(ExecuteFrameTransactionTest, call_trace)
{
    auto const tx = make_tx(
        {call_frame(FrameMode::Default, COUNTER),
         call_frame(FrameMode::Sender, REVERTER)});
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};

    auto const receipt = execute(tx, Senders{}, call_tracer);
    ASSERT_TRUE(receipt.has_value());
    ASSERT_EQ(call_frames.size(), 2);
    EXPECT_EQ(call_frames[0].depth, 0);
    EXPECT_EQ(call_frames[0].from, FRAME_ENTRY_POINT);
    EXPECT_EQ(call_frames[0].to, COUNTER);
    EXPECT_EQ(call_frames[0].gas, FRAME_GAS - COLD_ACCESS);
    EXPECT_EQ(
        call_frames[0].gas_used,
        receipt.value().frames[1].execution_gas_used - COLD_ACCESS);
    EXPECT_EQ(call_frames[1].depth, 0);
    EXPECT_EQ(call_frames[1].from, SENDER);
    EXPECT_EQ(call_frames[1].to, REVERTER);
}

TEST_F(ExecuteFrameTransactionTest, invalid)
{
    {
        auto tx = make_tx({transfer_frame(1_ether)});
        tx.sc.chain_id = *tx.sc.chain_id + 1;
        sign(tx);
        expect_invalid(tx, TransactionError::WrongChainId);
    }

    // Signed by another key.
    {
        auto tx = make_tx({transfer_frame(1_ether)});
        sign(tx, OTHER_KEY);
        expect_invalid(tx, TransactionError::InvalidFrame);
    }

    // Signed, but after the signature the frames changed.
    {
        auto tx = make_tx({transfer_frame(1_ether)});
        tx.frame.frames.back().value = 2_ether;
        expect_invalid(tx, TransactionError::InvalidFrame);
    }

    // Not admitted: no VERIFY frame.
    {
        auto tx = make_tx({});
        tx.frame.frames = {call_frame(FrameMode::Default, COUNTER)};
        sign(tx);
        expect_invalid(tx, MonadTransactionError::FirstFrameNotVerify);
    }

    expect_invalid(
        make_tx({transfer_frame(1_ether)}, 1), TransactionError::BadNonce);

    {
        auto tx = make_tx({transfer_frame(1_ether)});
        tx.frame.max_fee = gas_fee(tx) - 1;
        sign(tx);
        expect_invalid(tx, TransactionError::MaxFeeLessThanBase);
    }

    EXPECT_EQ(balance(RECIPIENT), 1);
}

TEST_F(ExecuteFrameTransactionTest, sender_cannot_pay)
{
    auto const tx = make_tx({});
    prepare([&tx](State &next) {
        next.subtract_from_balance(SENDER, 100_ether - gas_fee(tx) + 1);
    });
    expect_invalid(tx, MonadTransactionError::InsufficientBalanceForFee);

    prepare([](State &next) { next.add_to_balance(SENDER, 1); });
    run(tx);
    EXPECT_EQ(balance(SENDER), 0);
    EXPECT_EQ(nonce(SENDER), 1);
}

TEST_F(ExecuteFrameTransactionTest, sender_with_code)
{
    prepare([](State &next) {
        next.set_code(
            SENDER, 0xef0100000000000000000000000000000000000000c0_bytes);
    });
    expect_invalid(
        make_tx({transfer_frame(1_ether)}),
        MonadTransactionError::FrameSenderHasCode);
}

// A frame transaction names its sender, and the key of the system sender is
// public.
TEST_F(ExecuteFrameTransactionTest, system_sender)
{
    auto tx = make_tx({});
    tx.frame.sender = SYSTEM_SENDER;
    sign(tx);
    Senders senders{};
    senders.senders = {SYSTEM_SENDER};

    auto const result = execute(tx, senders);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.error(), SystemTransactionError::TypeNotLegacy);
}

// 100 MON less 95 leaves the sender below its 10 MON reserve.
TEST_F(ExecuteFrameTransactionTest, sender_dips_into_reserve_if_allowed)
{
    auto const tx = make_tx({transfer_frame(95_ether)});

    auto const receipt = run(tx);
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Success}));
    EXPECT_EQ(balance(SENDER), 5_ether - gas_fee(tx));
}

TEST_F(ExecuteFrameTransactionTest, sender_with_pending_transactions_cannot_dip)
{
    auto const tx = make_tx(
        {transfer_frame(95_ether), call_frame(FrameMode::Sender, COUNTER)});
    Senders senders{};
    senders.ancestors.insert(SENDER);

    auto const receipt = run(tx, senders);
    EXPECT_EQ(receipt.status, 1);
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Failure, Success}));
    EXPECT_EQ(balance(SENDER), 100_ether - gas_fee(tx));
    EXPECT_EQ(balance(RECIPIENT), 1);
    EXPECT_EQ(counter(), 1);
    EXPECT_EQ(nonce(SENDER), 1);
}

// The gas fee is charged against the reserve, so what the sender may spend
// besides is its balance less the reserve, whatever the fee.
TEST_F(ExecuteFrameTransactionTest, reserve_allows_for_the_gas_fee)
{
    Senders senders{};
    senders.ancestors.insert(SENDER);

    {
        auto const receipt =
            run(make_tx({transfer_frame(90_ether + 1)}), senders);
        EXPECT_EQ(statuses(receipt), (Statuses{Success, Failure}));
    }
    {
        auto const spendable = balance(SENDER) - 10_ether;
        auto const tx = make_tx({transfer_frame(spendable)}, 1);
        auto const receipt = run(tx, senders);
        EXPECT_EQ(statuses(receipt), (Statuses{Success, Success}));
        EXPECT_EQ(balance(SENDER), 10_ether - gas_fee(tx));
    }
}

// The sender is below its reserve once it has paid, which no frame it does
// not call can be blamed for.
TEST_F(ExecuteFrameTransactionTest, reserve_of_a_sender_that_does_not_call)
{
    prepare([](State &next) { next.subtract_from_balance(SENDER, 95_ether); });
    Senders senders{};
    senders.ancestors.insert(SENDER);

    auto const tx = make_tx({call_frame(FrameMode::Default, COUNTER)});
    auto const receipt = run(tx, senders);
    EXPECT_EQ(statuses(receipt), (Statuses{Success, Success}));
    EXPECT_EQ(counter(), 1);
    EXPECT_EQ(balance(SENDER), 5_ether - gas_fee(tx));
}
