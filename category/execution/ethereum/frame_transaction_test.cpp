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
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/signature.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/frame_transaction.hpp>
#include <category/execution/ethereum/validate_transaction_error.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::literals;

namespace
{
    using traits = MonadTraits<MONAD_NEXT_FRAMES>;

    constexpr auto SENDER = 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff_address;
    constexpr auto OTHER = 0x00000000000000000000000000000000000000aa_address;
    constexpr auto P256_SIGNER =
        0xd3a9f047ad43d7e2e4e7e491f1fe2e657a2651b6_address;
    constexpr auto DIGEST =
        0x0101010101010101010101010101010101010101010101010101010101010101_bytes32;
    constexpr auto OTHER_DIGEST =
        0x0202020202020202020202020202020202020202020202020202020202020202_bytes32;
    constexpr auto P256_ORDER =
        0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551_u256;

    constexpr uint8_t APPROVE =
        frame_flags::APPROVE_PAYMENT | frame_flags::APPROVE_EXECUTION;

    constexpr uint64_t MAX_U64 = std::numeric_limits<uint64_t>::max();

    struct Case
    {
        char const *name;
        Transaction tx;
        TransactionError error{TransactionError::Success};
    };

    void run(std::vector<Case> const &cases)
    {
        for (auto const &[name, tx, error] : cases) {
            SCOPED_TRACE(name);
            auto const result = static_validate_frame_transaction<traits>(tx);
            if (error == TransactionError::Success) {
                EXPECT_TRUE(result.has_value());
            }
            else if (result.has_error()) {
                EXPECT_EQ(result.error(), error);
            }
            else {
                ADD_FAILURE() << "accepted";
            }
        }
    }

    // With no signatures of its own, so that any change to it is valid.
    Transaction make_tx(
        std::vector<Frame> frames, std::vector<FrameSignature> signatures = {})
    {
        return Transaction{
            .sc = {.chain_id = 1},
            .type = TransactionType::eip8141,
            .frame = {
                .sender = SENDER,
                .frames = std::move(frames),
                .signatures = std::move(signatures)}};
    }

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

    Frame expiry_frame()
    {
        auto frame = make_frame(FrameMode::Verify, 0, EXPIRY_VERIFIER);
        frame.data = byte_string(8, 0x01);
        return frame;
    }

    byte_string address_bytes(Address const &address)
    {
        return byte_string{to_byte_string_view(address.bytes)};
    }

    // ethereum/execution-specs tests-bogota-devnet@v2.0.0,
    // eip8141_frame_transactions/static_validity/signature_constraints: the
    // entries of the cases secp256k1_digest_entry and p256_valid_entry that
    // sign `DIGEST`, the first with the key of `SENDER`.
    FrameSignature secp256k1_entry()
    {
        return FrameSignature{
            .scheme = FrameSignatureScheme::Secp256k1,
            .message = DIGEST,
            .signature =
                0x014633291736e0096674f81b60da784d2ccaf2ac1faa1e857b1e414481b895800e0b6118be709791a60743293c724069b158cdc586921eb951b88f82fa097a3a0a_bytes};
    }

    FrameSignature p256_entry()
    {
        return FrameSignature{
            .scheme = FrameSignatureScheme::P256,
            .signer = address_bytes(P256_SIGNER),
            .message = DIGEST,
            .signature =
                0x344372728b2e7d992e76fc836b134606b3ed88ad8934c020aa8946b90fc09a4f1695256f5464dda72bfbd6cb0d3fd89ca7380da0e476cbb5d94dc1507b77a88d6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5_bytes};
    }

    uint256_t word(FrameSignature const &entry, size_t const offset)
    {
        return load_be_unsafe<uint256_t>(entry.signature.data() + offset);
    }

    FrameSignature
    with_word(FrameSignature entry, size_t const offset, uint256_t const &value)
    {
        store_be(entry.signature.data() + offset, value);
        return entry;
    }

    Transaction signed_by(FrameSignature entry)
    {
        return make_tx(
            {make_frame(FrameMode::Verify, APPROVE)}, {std::move(entry)});
    }
}

TEST(FrameTransaction, vectors)
{
    struct Vector
    {
        char const *name;
        byte_string encoded;
        TransactionError error{TransactionError::Success};
        uint64_t intrinsic{};
    };

    // ethereum/execution-specs tests-bogota-devnet@v2.0.0,
    // eip8141_frame_transactions/static_validity.
    std::vector<Vector> const vectors{
        {.name = "zero_address_sender",
         .encoded =
             0x06f501c080940000000000000000000000000000000000000000cfce010380c8830186a083061a808080c0ca880de0b6b3a764000080c0_bytes,
         .intrinsic = 0x30db},
        {.name = "sender_frame_with_value",
         .encoded =
             0x06f8a101c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffdece010380c8830186a083061a808080ce028080c8830186a083061a800180f85cf85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841003975110fd0d805a26f7eaa6b581b186f6effa187137566a0c0f8f0dcdea4d35363f18ade1a71ae14583278d6f21015cb81b395926272a2680f99b1ff8a89686dca880de0b6b3a764000080c0_bytes,
         .intrinsic = 0x42f6},
        {.name = "atomic_batch_of_default_frames",
         .encoded =
             0x06f8b001c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffedce010380c8830186a083061a808080ce800480c8830186a083061a808080ce808080c8830186a083061a808080f85cf85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b84100bf3d23fad68544fc7a44bba876be8cef950c12f9a9e9b0ecb6e2156d6784b7b977d0e184815043a30177c5933d1c33718f600c1251f4efaac7bcd55cff0da38cca880de0b6b3a764000080c0_bytes,
         .intrinsic = 0x44d1},
        {.name = "arbitrary_entry",
         .encoded =
             0x06f89c01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f866f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841018a26727bd70c369e5eba0d81b59eb1a445577bb633dd8cb788bf51ad40deab3842cb4444249b2c78845d9d8564dfdc4eeb72710730112bfe94d2693e5e5dc85cc980808085abababababca880de0b6b3a764000080c0_bytes,
         .intrinsic = 0x41cf},
        {.name = "secp256k1_digest_entry",
         .encoded =
             0x06f8fa01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f8c4f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841018dac9bc36d72da081b2c38c6b8f5743bbe9a7cdea8ba22063ea94392e62e81ef14b6d75fced9fb24056314fd0d90cc2c01c12204d926e4fbeaddc7f1a4fc4c12f8660180a00101010101010101010101010101010101010101010101010101010101010101b841014633291736e0096674f81b60da784d2ccaf2ac1faa1e857b1e414481b895800e0b6118be709791a60743293c724069b158cdc586921eb951b88f82fa097a3a0aca880de0b6b3a764000080c0_bytes,
         .intrinsic = 0x521b},
        {.name = "p256_valid_entry",
         .encoded =
             0x06f9014e01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f90117f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b84101ed9a3919c5ae6c67df55e8c2ca5a974202b4da6ca15b1b9cd65bb95aa9cf7e8b047062a74b62b28d99a818ae42a73e169cadf6986dc2f967bd86902a3b9986a4f8b90294d3a9f047ad43d7e2e4e7e491f1fe2e657a2651b6a00101010101010101010101010101010101010101010101010101010101010101b880344372728b2e7d992e76fc836b134606b3ed88ad8934c020aa8946b90fc09a4f1695256f5464dda72bfbd6cb0d3fd89ca7380da0e476cbb5d94dc1507b77a88d6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5ca880de0b6b3a764000080c0_bytes,
         .intrinsic = 0x6687},
        {.name = "verify_frame_with_value",
         .encoded =
             0x06f89201c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a800180f85cf85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841016246b71585570f118ca7b6ba70221c7a129ab600ad17b39887fd627da2823f043210691751cbc0c388eb449febb70c133e3ece3ec7878a55470b2083e4209b9dca880de0b6b3a764000080c0_bytes,
         .error = TransactionError::InvalidFrame},
        {.name = "nonce_overflow",
         .encoded =
             0x06f89a01c088ffffffffffffffff94f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f85cf85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841004b4983be55ef28c0aff39b19f83160dfbdb40373cc0cb4dcf2e1b925ee0ad0f03aba441c4af9b1ff454e0ba2f249528b75d59ea1e30a6abe0d91424eeb891372ca880de0b6b3a764000080c0_bytes,
         .error = TransactionError::NonceExceedsMax},
        {.name = "invalid_blob_hash_version",
         .encoded =
             0x06f8b301c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f85cf85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b84100cc65965d636692cfc2a8955540468d8028302bea0d0892e7cff8562ad650779c0c33c2ccc828ece4df7e006560f5f5a9f15fa191b6622d9e2e84f8774a54018cca880de0b6b3a764000080e1a00200000000000000000000000000000000000000000000000000000000000000_bytes,
         .error = TransactionError::BlobsNotSupported},
        {.name = "secp256k1_wrong_key",
         .encoded =
             0x06f8fa01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f8c4f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b84101b20d437bbaeb1ecb45dfc9135c5eff702619022b60e6fbc0e866e045e7e4286357d79cf850a0334020f8f21f8b55d4e672413f1b4c983acd169c3736125d1ca2f8660180a00101010101010101010101010101010101010101010101010101010101010101b84101747a6c6bd9a8ff0b77a99b8f274f5df5198b5dddc33edd4bc89e459d13dfa6177431bfa016325b8f27491781d1c462999f1dde760560373a517d29161c2df139ca880de0b6b3a764000080c0_bytes,
         .error = TransactionError::InvalidFrame},
        {.name = "p256_signature_over_different_digest",
         .encoded =
             0x06f9014e01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f90117f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b8410122e0f2f7a24ac477ddc2770d9ccc4970b51e20104fdc095e8c9018366695ddda31f04f9ba1345e1a9afddafb3e7a840771dc29146dee6a8b84b99d236bcf5875f8b90294d3a9f047ad43d7e2e4e7e491f1fe2e657a2651b6a00202020202020202020202020202020202020202020202020202020202020202b880344372728b2e7d992e76fc836b134606b3ed88ad8934c020aa8946b90fc09a4f1695256f5464dda72bfbd6cb0d3fd89ca7380da0e476cbb5d94dc1507b77a88d6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5ca880de0b6b3a764000080c0_bytes,
         .error = TransactionError::InvalidSignature},
    };

    for (auto const &[name, encoded, error, intrinsic] : vectors) {
        SCOPED_TRACE(name);
        byte_string_view view{encoded};
        auto const tx = rlp::decode_transaction(view);
        ASSERT_TRUE(tx.has_value());
        auto const result =
            static_validate_frame_transaction<traits>(tx.value());
        if (error == TransactionError::Success) {
            ASSERT_TRUE(result.has_value());
            EXPECT_EQ(result.value().gas.intrinsic, intrinsic);
            EXPECT_EQ(
                result.value().gas.frame_gas,
                tx.value().frame.frames.size() * 500'000);
        }
        else {
            ASSERT_TRUE(result.has_error());
            EXPECT_EQ(result.error(), error);
        }
    }
}

TEST(FrameTransaction, fields)
{
    auto const with = [](auto const change) {
        auto tx = make_tx({make_frame(FrameMode::Verify, APPROVE)});
        change(tx);
        return tx;
    };

    run({
        {"valid", with([](Transaction &) {})},
        {"nonce keys",
         with([](Transaction &tx) { tx.frame.nonce_keys = {1}; }),
         TransactionError::NonceKeysNotSupported},
        {"nonce below max",
         with([](Transaction &tx) { tx.nonce = MAX_U64 - 1; })},
        {"nonce at max",
         with([](Transaction &tx) { tx.nonce = MAX_U64; }),
         TransactionError::NonceExceedsMax},
        {"blob",
         with([](Transaction &tx) {
             tx.blob_versioned_hashes = {
                 0x0100000000000000000000000000000000000000000000000000000000000000_bytes32};
         }),
         TransactionError::BlobsNotSupported},
        {"no frames", make_tx({}), TransactionError::InvalidFrame},
        {"most frames",
         make_tx(std::vector<Frame>(
             MAX_FRAMES_PER_TX, make_frame(FrameMode::Default)))},
        {"too many frames",
         make_tx(std::vector<Frame>(
             MAX_FRAMES_PER_TX + 1, make_frame(FrameMode::Default))),
         TransactionError::InvalidFrame},
    });
}

TEST(FrameTransaction, frames)
{
    using enum FrameMode;
    using namespace frame_flags;

    auto const valued = [](Frame frame) {
        frame.value = 1;
        return frame;
    };
    auto const with_state_gas = [](Frame frame) {
        frame.state_gas_limit = 1;
        return frame;
    };
    auto const with_data = [](Frame frame, size_t const size) {
        frame.data = byte_string(size, 0x01);
        return frame;
    };
    auto const with_flags = [](Frame frame, uint8_t const flags) {
        frame.flags = flags;
        return frame;
    };

    run({
        {"every mode",
         make_tx(
             {make_frame(Verify, APPROVE),
              make_frame(Default),
              make_frame(Sender),
              make_frame(Assert)})},
        {"undefined mode",
         make_tx({make_frame(static_cast<FrameMode>(4))}),
         TransactionError::InvalidFrame},
        {"reserved flag",
         make_tx({make_frame(Default, 8)}),
         TransactionError::InvalidFrame},

        {"sender frame with value", make_tx({valued(make_frame(Sender))})},
        {"default frame with value",
         make_tx({valued(make_frame(Default))}),
         TransactionError::InvalidFrame},
        {"verify frame with value",
         make_tx({valued(make_frame(Verify))}),
         TransactionError::InvalidFrame},
        {"assert frame with value",
         make_tx({valued(make_frame(Assert))}),
         TransactionError::InvalidFrame},

        {"assert frames last",
         make_tx({make_frame(Sender), make_frame(Assert), make_frame(Assert)})},
        {"frame after an assert frame",
         make_tx({make_frame(Assert), make_frame(Sender)}),
         TransactionError::InvalidFrame},

        {"approve execution at the sender",
         make_tx({make_frame(Verify, APPROVE_EXECUTION, SENDER)})},
        {"approve execution elsewhere",
         make_tx({make_frame(Verify, APPROVE_EXECUTION, OTHER)}),
         TransactionError::InvalidFrame},
        {"approve payment elsewhere",
         make_tx({make_frame(Verify, APPROVE_PAYMENT, OTHER)})},

        {"batch",
         make_tx(
             {make_frame(Default, ATOMIC_BATCH),
              make_frame(Sender, ATOMIC_BATCH),
              make_frame(Default)})},
        {"batch flag on the last frame",
         make_tx({make_frame(Default), make_frame(Default, ATOMIC_BATCH)}),
         TransactionError::InvalidFrame},
        {"batch flag on a verify frame",
         make_tx({make_frame(Verify, ATOMIC_BATCH), make_frame(Default)}),
         TransactionError::InvalidFrame},
        {"batch flag on an assert frame",
         make_tx({make_frame(Assert, ATOMIC_BATCH), make_frame(Assert)}),
         TransactionError::InvalidFrame},
        {"batch ending in a verify frame",
         make_tx({make_frame(Default, ATOMIC_BATCH), make_frame(Verify)}),
         TransactionError::InvalidFrame},
        {"batch ending in an assert frame",
         make_tx({make_frame(Default, ATOMIC_BATCH), make_frame(Assert)}),
         TransactionError::InvalidFrame},
        {"approval in a batch",
         make_tx(
             {make_frame(Default, ATOMIC_BATCH | APPROVE_PAYMENT),
              make_frame(Default)}),
         TransactionError::InvalidFrame},
        {"approval at the end of a batch",
         make_tx(
             {make_frame(Default, ATOMIC_BATCH),
              make_frame(Default, APPROVE_PAYMENT)}),
         TransactionError::InvalidFrame},
        {"approval after a batch",
         make_tx(
             {make_frame(Default, ATOMIC_BATCH),
              make_frame(Default),
              make_frame(Default, APPROVE_PAYMENT)})},

        {"expiry frame", make_tx({expiry_frame(), make_frame(Default)})},
        {"two expiry frames",
         make_tx({expiry_frame(), expiry_frame()}),
         TransactionError::InvalidFrame},
        {"expiry frame with flags",
         make_tx({with_flags(expiry_frame(), APPROVE_PAYMENT)}),
         TransactionError::InvalidFrame},
        {"expiry frame with state gas",
         make_tx({with_state_gas(expiry_frame())}),
         TransactionError::InvalidFrame},
        {"expiry frame with short data",
         make_tx({with_data(expiry_frame(), 7)}),
         TransactionError::InvalidFrame},
        {"expiry frame with long data",
         make_tx({with_data(expiry_frame(), 9)}),
         TransactionError::InvalidFrame},
        {"default frame at the expiry verifier",
         make_tx({with_data(make_frame(Default, 0, EXPIRY_VERIFIER), 9)})},
    });
}

TEST(FrameTransaction, signatures)
{
    auto const secp256k1 = secp256k1_entry();
    auto const p256 = p256_entry();
    auto const secp256k1_order = Secp256k1Signature::secp256k1_order;

    auto const with = [](FrameSignature entry, auto const change) {
        change(entry);
        return signed_by(std::move(entry));
    };
    auto const resized = [&with](FrameSignature entry, size_t const size) {
        return with(std::move(entry), [size](FrameSignature &changed) {
            changed.signature.resize(size);
        });
    };
    auto const with_signer = [&with](FrameSignature entry, byte_string signer) {
        return with(std::move(entry), [&signer](FrameSignature &changed) {
            changed.signer = signer;
        });
    };
    auto const with_message =
        [&with](FrameSignature entry, std::optional<bytes32_t> const message) {
            return with(std::move(entry), [&message](FrameSignature &changed) {
                changed.message = message;
            });
        };
    auto const with_recovery_id =
        [&with](FrameSignature entry, uint8_t const id) {
            return with(std::move(entry), [id](FrameSignature &changed) {
                changed.signature[0] = id;
            });
        };

    auto secp256k1_high_s =
        with_word(secp256k1, 33, secp256k1_order - word(secp256k1, 33));
    secp256k1_high_s.signature[0] ^= 1;

    auto p256_off_curve = p256;
    p256_off_curve.signature.back() ^= 1;

    run({
        {"secp256k1", signed_by(secp256k1)},
        {"secp256k1 naming the sender",
         with_signer(secp256k1, address_bytes(SENDER))},
        {"secp256k1 by another signer",
         with_signer(secp256k1, address_bytes(OTHER)),
         TransactionError::InvalidFrame},
        {"secp256k1 short signer",
         with_signer(secp256k1, byte_string(19, 0x01)),
         TransactionError::InvalidFrame},
        {"secp256k1 long signer",
         with_signer(secp256k1, byte_string(21, 0x01)),
         TransactionError::InvalidFrame},
        {"secp256k1 over another digest",
         with_message(secp256k1, OTHER_DIGEST),
         TransactionError::InvalidFrame},
        {"secp256k1 over another transaction",
         with_message(secp256k1, std::nullopt),
         TransactionError::InvalidFrame},
        {"secp256k1 zero digest",
         with_message(secp256k1, bytes32_t{}),
         TransactionError::InvalidFrame},
        {"secp256k1 empty",
         resized(secp256k1, 0),
         TransactionError::InvalidSignature},
        {"secp256k1 short",
         resized(secp256k1, 64),
         TransactionError::InvalidSignature},
        {"secp256k1 long",
         resized(secp256k1, 66),
         TransactionError::InvalidSignature},
        {"secp256k1 recovery id 2",
         with_recovery_id(secp256k1, 2),
         TransactionError::InvalidSignature},
        {"secp256k1 recovery id 27",
         with_recovery_id(secp256k1, 27),
         TransactionError::InvalidSignature},
        {"secp256k1 zero r",
         signed_by(with_word(secp256k1, 1, 0)),
         TransactionError::InvalidSignature},
        {"secp256k1 r at the order",
         signed_by(with_word(secp256k1, 1, secp256k1_order)),
         TransactionError::InvalidSignature},
        {"secp256k1 zero s",
         signed_by(with_word(secp256k1, 33, 0)),
         TransactionError::InvalidSignature},
        {"secp256k1 high s",
         signed_by(secp256k1_high_s),
         TransactionError::InvalidSignature},

        {"p256", signed_by(p256)},
        {"p256 naming no signer",
         with_signer(p256, {}),
         TransactionError::InvalidFrame},
        {"p256 by another signer",
         with_signer(p256, address_bytes(SENDER)),
         TransactionError::InvalidFrame},
        {"p256 over another digest",
         with_message(p256, OTHER_DIGEST),
         TransactionError::InvalidSignature},
        {"p256 short", resized(p256, 127), TransactionError::InvalidSignature},
        {"p256 long", resized(p256, 129), TransactionError::InvalidSignature},
        {"p256 zero r",
         signed_by(with_word(p256, 0, 0)),
         TransactionError::InvalidSignature},
        {"p256 r at the order",
         signed_by(with_word(p256, 0, P256_ORDER)),
         TransactionError::InvalidSignature},
        {"p256 zero s",
         signed_by(with_word(p256, 32, 0)),
         TransactionError::InvalidSignature},
        {"p256 high s",
         signed_by(with_word(p256, 32, P256_ORDER - word(p256, 32))),
         TransactionError::InvalidSignature},
        {"p256 key off the curve",
         signed_by(p256_off_curve),
         TransactionError::InvalidSignature},

        {"arbitrary",
         signed_by(FrameSignature{
             .scheme = FrameSignatureScheme::Arbitrary,
             .signature = byte_string(5, 0xab)})},
        {"arbitrary with a digest",
         signed_by(FrameSignature{
             .scheme = FrameSignatureScheme::Arbitrary, .message = DIGEST})},
        {"arbitrary with a signer",
         signed_by(FrameSignature{
             .scheme = FrameSignatureScheme::Arbitrary,
             .signer = address_bytes(SENDER)}),
         TransactionError::InvalidFrame},
        {"arbitrary zero digest",
         signed_by(FrameSignature{
             .scheme = FrameSignatureScheme::Arbitrary,
             .message = bytes32_t{}}),
         TransactionError::InvalidFrame},
        {"undefined scheme",
         signed_by(
             FrameSignature{.scheme = static_cast<FrameSignatureScheme>(3)}),
         TransactionError::InvalidFrame},
    });

    auto const result = static_validate_frame_transaction<traits>(make_tx(
        {make_frame(FrameMode::Verify, APPROVE)},
        {secp256k1, p256, FrameSignature{}}));
    ASSERT_TRUE(result.has_value());
    EXPECT_EQ(
        result.value().signers,
        (std::vector<std::optional<Address>>{
            SENDER, P256_SIGNER, std::nullopt}));
}

TEST(FrameTransaction, gas)
{
    // 0xc0 for no nonce keys, then 0x80 for a zero nonce.
    constexpr uint64_t NONCE_TOKENS = 8;
    constexpr uint64_t BASE = 12'000 + 475;

    auto const gas = [](Transaction const &tx) {
        auto const result = frame_transaction_gas<traits>(tx);
        EXPECT_TRUE(result.has_value());
        return result.value();
    };
    auto const intrinsic = [&gas](Transaction const &tx) {
        return gas(tx).intrinsic;
    };

    {
        auto frame = make_frame(FrameMode::Verify, APPROVE);
        frame.state_gas_limit = 400'000;
        auto const result = gas(make_tx({frame}));
        EXPECT_EQ(result.intrinsic, BASE + NONCE_TOKENS * 4);
        EXPECT_EQ(result.floor, BASE + NONCE_TOKENS * 10);
        EXPECT_EQ(result.frame_gas, 500'000);
        EXPECT_EQ(result.gas_limit(), result.intrinsic + 500'000);
    }

    {
        auto const result = gas(make_tx(
            {make_frame(FrameMode::Verify),
             make_frame(FrameMode::Default),
             make_frame(FrameMode::Sender)}));
        EXPECT_EQ(result.intrinsic, BASE + 2 * 475 + NONCE_TOKENS * 4);
        EXPECT_EQ(result.frame_gas, 300'000);
    }

    {
        auto tx = make_tx({make_frame(FrameMode::Default)});
        tx.nonce = 1;
        EXPECT_EQ(intrinsic(tx), BASE + NONCE_TOKENS * 4);
        tx.nonce = 0x80;
        EXPECT_EQ(intrinsic(tx), BASE + (NONCE_TOKENS + 4) * 4);
    }

    {
        auto frame = make_frame(FrameMode::Default);
        frame.data = {0x00, 0x00, 0x01};
        auto const result = gas(make_tx({frame}));
        EXPECT_EQ(result.intrinsic, BASE + (NONCE_TOKENS + 6) * 4);
        EXPECT_EQ(result.floor, BASE + (NONCE_TOKENS + 6) * 10);
    }

    {
        auto frame = make_frame(FrameMode::Default);
        frame.execution_gas_limit = 0;
        frame.data = byte_string(1'000, 0x01);
        auto const result = gas(make_tx({frame}));
        EXPECT_EQ(result.intrinsic, BASE + (NONCE_TOKENS + 4'000) * 4);
        EXPECT_EQ(result.floor, BASE + (NONCE_TOKENS + 4'000) * 10);
        EXPECT_EQ(result.gas_limit(), result.floor);
    }

    {
        auto frame = make_frame(FrameMode::Sender);
        frame.value = 1;
        EXPECT_EQ(intrinsic(make_tx({frame})), BASE + NONCE_TOKENS * 4);
        frame.to = SENDER;
        EXPECT_EQ(intrinsic(make_tx({frame})), BASE + NONCE_TOKENS * 4);
        frame.to = OTHER;
        EXPECT_EQ(intrinsic(make_tx({frame})), BASE + 6'000 + NONCE_TOKENS * 4);
        frame.value = 0;
        EXPECT_EQ(intrinsic(make_tx({frame})), BASE + NONCE_TOKENS * 4);
    }

    {
        auto const signed_gas = [&intrinsic](FrameSignature entry) {
            return intrinsic(make_tx(
                       {make_frame(FrameMode::Default)}, {std::move(entry)})) -
                   BASE - NONCE_TOKENS * 4;
        };

        // A signature over the signing hash is priced as if it had no zero
        // bytes.
        EXPECT_EQ(
            signed_gas(FrameSignature{
                .scheme = FrameSignatureScheme::Arbitrary,
                .signature = byte_string(5, 0x00)}),
            100 + 20 * 4);
        EXPECT_EQ(
            signed_gas(FrameSignature{
                .scheme = FrameSignatureScheme::Arbitrary,
                .message = DIGEST,
                .signature = byte_string(5, 0x00)}),
            100 + (128 + 5) * 4);
        EXPECT_EQ(
            signed_gas(FrameSignature{
                .scheme = FrameSignatureScheme::Secp256k1,
                .signer = byte_string(20, 0x01),
                .signature = byte_string(65, 0x00)}),
            2'800 + (80 + 260) * 4);
        EXPECT_EQ(
            signed_gas(FrameSignature{
                .scheme = FrameSignatureScheme::P256,
                .message = DIGEST,
                .signature = byte_string(128, 0x00)}),
            6'700 + (128 + 128) * 4);
    }

    {
        auto const fails_with = [](Transaction const &tx,
                                   TransactionError const error) {
            auto const result = frame_transaction_gas<traits>(tx);
            return result.has_error() && result.error() == error;
        };

        auto frame = make_frame(FrameMode::Default);
        frame.execution_gas_limit = MAX_U64;
        EXPECT_TRUE(fails_with(
            make_tx({frame, frame}), TransactionError::GasLimitOverflow));
        EXPECT_TRUE(
            fails_with(make_tx({frame}), TransactionError::GasLimitOverflow));
        frame.execution_gas_limit = 1;
        frame.state_gas_limit = MAX_U64;
        EXPECT_TRUE(
            fails_with(make_tx({frame}), TransactionError::GasLimitOverflow));
        frame.state_gas_limit = MAX_U64 - 1 - BASE - NONCE_TOKENS * 4;
        EXPECT_EQ(gas(make_tx({frame})).gas_limit(), MAX_U64);

        EXPECT_TRUE(fails_with(
            make_tx(
                {make_frame(FrameMode::Default)},
                {FrameSignature{
                    .scheme = static_cast<FrameSignatureScheme>(3)}}),
            TransactionError::InvalidFrame));
    }
}

TEST(FrameTransaction, gas_price)
{
    constexpr FrameTransactionGas GAS{.intrinsic = 20'000, .frame_gas = 80'000};
    constexpr uint256_t BASE_FEE = 50;

    auto const price = [&](uint256_t const &max_fee,
                           uint256_t const &max_priority_fee_per_gas) {
        auto tx = make_tx({make_frame(FrameMode::Default)});
        tx.frame.max_fee = max_fee;
        tx.max_priority_fee_per_gas = max_priority_fee_per_gas;
        return frame_gas_price(tx, GAS, BASE_FEE);
    };
    auto const fails = [&](uint256_t const &max_fee) {
        auto const result = price(max_fee, 0);
        return result.has_error() &&
               result.error() == TransactionError::MaxFeeLessThanBase;
    };

    EXPECT_TRUE(fails(0));
    EXPECT_TRUE(fails(100'000 * 50 - 1));
    EXPECT_EQ(price(100'000 * 50, 0).value(), 50);
    EXPECT_EQ(price(100'000 * 50, 7).value(), 50);

    // The priority fee takes what the base fee leaves of the budget.
    EXPECT_EQ(price(100'000 * 60, 7).value(), 57);
    EXPECT_EQ(price(100'000 * 60, 10).value(), 60);
    EXPECT_EQ(price(100'000 * 60, 11).value(), 60);
    EXPECT_EQ(price(100'000 * 60 + 99'999, 11).value(), 60);
    EXPECT_EQ(price(100'000 * 61, 11).value(), 61);

    constexpr auto MAX_U256 = std::numeric_limits<uint256_t>::max();
    EXPECT_EQ(price(MAX_U256, 7).value(), 57);
    EXPECT_EQ(price(MAX_U256, MAX_U256).value(), MAX_U256 / 100'000);
}
