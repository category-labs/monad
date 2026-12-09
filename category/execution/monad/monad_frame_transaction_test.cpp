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
#include <category/core/hex.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/test/test_traits_state.hpp>
#include <category/execution/monad/frame_transaction.hpp>
#include <category/execution/monad/validate_monad_transaction.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <optional>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::literals;

namespace
{
    using traits = MonadTraits<MONAD_NEXT_FRAMES>;
    using Signers = std::vector<std::optional<Address>>;

    constexpr auto SENDER = 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff_address;
    constexpr auto OTHER = 0x00000000000000000000000000000000000000aa_address;

    constexpr uint8_t APPROVE =
        frame_flags::APPROVE_PAYMENT | frame_flags::APPROVE_EXECUTION;

    constexpr uint64_t MIN_VERIFY_FRAME_GAS = 10'100;

    Frame make_frame(
        FrameMode const mode, uint8_t const flags = 0,
        std::optional<Address> const to = std::nullopt)
    {
        return Frame{
            .mode = mode,
            .flags = flags,
            .to = to,
            .execution_gas_limit = 100'000};
    }

    Frame verify_frame()
    {
        return make_frame(FrameMode::Verify, APPROVE);
    }

    FrameSignature make_signature(
        FrameSignatureScheme const scheme = FrameSignatureScheme::Secp256k1)
    {
        return FrameSignature{
            .scheme = scheme, .signature = byte_string(65, 0x01)};
    }

    Transaction make_tx(
        std::vector<Frame> frames,
        std::vector<FrameSignature> signatures = {make_signature()})
    {
        return Transaction{
            .sc = {.chain_id = 1},
            .type = TransactionType::eip8141,
            .frame = {
                .sender = SENDER,
                .frames = std::move(frames),
                .signatures = std::move(signatures)}};
    }

    struct FrameTransactionAdmission
        : public InMemoryStateTestBase
        , public ::testing::Test
    {
        Result<void> admit(Transaction const &tx, Signers signers = {SENDER})
        {
            return validate_frame_transaction_admission<traits>(
                tx,
                FrameTransactionValidation{.signers = std::move(signers)},
                state);
        }

        Result<void> admit_encoded(byte_string const &encoded)
        {
            byte_string_view view{encoded};
            auto const tx = rlp::decode_transaction(view);
            MONAD_ASSERT(tx.has_value());
            auto const validation =
                static_validate_frame_transaction<traits>(tx.value());
            MONAD_ASSERT(validation.has_value());
            return validate_frame_transaction_admission<traits>(
                tx.value(), validation.value(), state);
        }

        bool rejects(
            Transaction const &tx, MonadTransactionError const error,
            Signers signers = {SENDER})
        {
            auto const result = admit(tx, std::move(signers));
            return result.has_error() && result.error() == error;
        }
    };
}

TEST_F(FrameTransactionAdmission, vectors)
{
    // ethereum/execution-specs tests-bogota-devnet@v2.0.0,
    // eip8141_frame_transactions/static_validity: the cases
    // sender_frame_with_value and arbitrary_entry.
    EXPECT_TRUE(
        admit_encoded(
            0x06f8a101c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffdece010380c8830186a083061a808080ce028080c8830186a083061a800180f85cf85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841003975110fd0d805a26f7eaa6b581b186f6effa187137566a0c0f8f0dcdea4d35363f18ade1a71ae14583278d6f21015cb81b395926272a2680f99b1ff8a89686dca880de0b6b3a764000080c0_bytes)
            .has_value());

    auto const second_signature = admit_encoded(
        0x06f89c01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f866f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841018a26727bd70c369e5eba0d81b59eb1a445577bb633dd8cb788bf51ad40deab3842cb4444249b2c78845d9d8564dfdc4eeb72710730112bfe94d2693e5e5dc85cc980808085abababababca880de0b6b3a764000080c0_bytes);
    ASSERT_TRUE(second_signature.has_error());
    EXPECT_EQ(
        second_signature.error(),
        MonadTransactionError::FrameSignatureCountNotOne);
}

TEST_F(FrameTransactionAdmission, frames)
{
    using enum FrameMode;
    using enum MonadTransactionError;
    using namespace frame_flags;

    auto const expiry = [] {
        auto frame = make_frame(Verify, 0, EXPIRY_VERIFIER);
        frame.data = byte_string(8, 0x01);
        return frame;
    };

    EXPECT_TRUE(admit(make_tx({verify_frame()})).has_value());
    EXPECT_TRUE(
        admit(make_tx({make_frame(Verify, APPROVE, SENDER)})).has_value());
    EXPECT_TRUE(admit(make_tx(
                          {verify_frame(),
                           make_frame(Sender),
                           make_frame(Default, ATOMIC_BATCH, OTHER),
                           make_frame(Default, 0, OTHER),
                           make_frame(Assert)}))
                    .has_value());

    EXPECT_TRUE(rejects(make_tx({make_frame(Sender)}), FirstFrameNotVerify));
    EXPECT_TRUE(rejects(
        make_tx({make_frame(Default, 0, OTHER), verify_frame()}),
        FirstFrameNotVerify));

    EXPECT_TRUE(rejects(
        make_tx({verify_frame(), make_frame(Verify, 0, OTHER)}),
        MultipleVerifyFrames));
    EXPECT_TRUE(
        rejects(make_tx({verify_frame(), expiry()}), MultipleVerifyFrames));

    for (auto const flags : std::initializer_list<uint8_t>{
             0, APPROVE_PAYMENT, APPROVE_EXECUTION}) {
        EXPECT_TRUE(rejects(
            make_tx({make_frame(Verify, flags)}), VerifyFrameMissingApproval));
    }

    EXPECT_TRUE(rejects(
        make_tx({verify_frame(), make_frame(Default, APPROVE_PAYMENT, OTHER)}),
        ApprovalOutsideVerifyFrame));
    EXPECT_TRUE(rejects(
        make_tx({verify_frame(), make_frame(Sender, APPROVE_EXECUTION)}),
        ApprovalOutsideVerifyFrame));
}

TEST_F(FrameTransactionAdmission, verify_frame_gas)
{
    auto const with_gas = [](uint64_t const execution, uint64_t const state) {
        auto frame = verify_frame();
        frame.execution_gas_limit = execution;
        frame.state_gas_limit = state;
        return make_tx({frame});
    };

    EXPECT_TRUE(admit(with_gas(MIN_VERIFY_FRAME_GAS, 0)).has_value());
    EXPECT_TRUE(admit(with_gas(MIN_VERIFY_FRAME_GAS - 1, 1)).has_value());
    EXPECT_TRUE(admit(with_gas(0, MIN_VERIFY_FRAME_GAS)).has_value());
    EXPECT_TRUE(rejects(
        with_gas(MIN_VERIFY_FRAME_GAS - 1, 0),
        MonadTransactionError::VerifyFrameGasTooLow));
    EXPECT_TRUE(
        rejects(with_gas(0, 0), MonadTransactionError::VerifyFrameGasTooLow));
}

TEST_F(FrameTransactionAdmission, signature)
{
    using enum MonadTransactionError;

    EXPECT_TRUE(admit(make_tx(
                          {verify_frame()},
                          {make_signature(FrameSignatureScheme::P256)}))
                    .has_value());

    EXPECT_TRUE(
        rejects(make_tx({verify_frame()}, {}), FrameSignatureCountNotOne, {}));
    EXPECT_TRUE(rejects(
        make_tx({verify_frame()}, {make_signature(), make_signature()}),
        FrameSignatureCountNotOne,
        {SENDER, SENDER}));

    auto digest = make_signature();
    digest.message =
        0x0101010101010101010101010101010101010101010101010101010101010101_bytes32;
    EXPECT_TRUE(rejects(
        make_tx({verify_frame()}, {digest}), FrameSignatureDigestNotSupported));

    EXPECT_TRUE(rejects(
        make_tx(
            {verify_frame()},
            {make_signature(FrameSignatureScheme::Arbitrary)}),
        FrameSignatureNotVerified,
        {std::nullopt}));

    EXPECT_TRUE(
        rejects(make_tx({verify_frame()}), FrameSignerNotSender, {OTHER}));
}

TEST_F(FrameTransactionAdmission, sender_code)
{
    auto const tx = make_tx({verify_frame()});

    state.add_to_balance(SENDER, 1);
    state.add_to_balance(OTHER, 1);
    state.set_code(OTHER, 0x00_bytes);
    EXPECT_TRUE(admit(tx).has_value());

    // EIP-7702
    state.set_code(
        SENDER, 0xef01001122334455112233445511223344551122334455_bytes);
    EXPECT_TRUE(rejects(tx, MonadTransactionError::FrameSenderHasCode));

    state.set_code(SENDER, 0x00_bytes);
    EXPECT_TRUE(rejects(tx, MonadTransactionError::FrameSenderHasCode));
}
