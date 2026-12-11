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

#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/core/keccak.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/ecrecover.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/receipt_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <category/execution/ethereum/test/monad_transaction_fixture.hpp>

#include <gtest/gtest.h>
#include <nlohmann/json.hpp>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

using namespace monad;

namespace
{
    byte_string field(nlohmann::json const &vector, char const *const key)
    {
        return from_hex(vector[key].get<std::string>()).value();
    }

    byte_string
    string_frame(size_t const length, byte_string_view const payload)
    {
        byte_string out;
        if (length <= 55) {
            out.push_back(0x80 + static_cast<unsigned char>(length));
        }
        else {
            auto const size = rlp::to_big_compact(length);
            out.push_back(0xb7 + static_cast<unsigned char>(size.size()));
            out += size;
        }
        out += payload;
        return out;
    }

    // A type 0x40 transaction split into its chain ID item and its features.
    struct NativeParts
    {
        byte_string chain;
        std::vector<byte_string> features;
    };

    NativeParts split_features(byte_string const &canonical)
    {
        byte_string_view view{canonical};
        view.remove_prefix(1);
        auto payload = rlp::parse_list_metadata(view).value();
        auto const before_chain = payload;
        rlp::parse_string_metadata(payload).value();
        NativeParts parts{
            .chain = byte_string{before_chain.substr(
                0, before_chain.size() - payload.size())},
            .features = {}};
        auto feature_payload = rlp::parse_list_metadata(payload).value();
        while (!feature_payload.empty()) {
            parts.features.emplace_back(
                rlp::parse_list_metadata_raw(feature_payload).value());
        }
        return parts;
    }

    void expect_rejected(
        byte_string const &chain, std::vector<byte_string> const &features,
        std::optional<rlp::DecodeError> const expected = std::nullopt)
    {
        byte_string body;
        for (auto const &feature : features) {
            body += feature;
        }
        auto const raw = byte_string(1, 0x40) +
                         rlp::encode_list2(chain, rlp::encode_list2(body));
        byte_string_view input{raw};
        auto const result = rlp::decode_transaction(input);
        ASSERT_TRUE(result.has_error());
        if (expected) {
            EXPECT_EQ(result.error(), *expected);
        }
    }
}

TEST(MonadTransaction, BlockItemsRequireExactStringFraming)
{
    for (auto const &vector : test::monad_transaction_vectors()) {
        SCOPED_TRACE(vector["name"].get<std::string>());
        auto const canonical = field(vector, "canonical");
        auto const wrapped = rlp::encode_string2(canonical);
        Transaction const legacy{};
        auto const legacy_bytes = rlp::encode_transaction(legacy);
        auto const valid_list =
            rlp::encode_list2(legacy_bytes, wrapped, wrapped);
        byte_string_view view{valid_list};
        auto const decoded = rlp::decode_transaction_list(view);
        ASSERT_TRUE(decoded.has_value());
        ASSERT_TRUE(view.empty());
        ASSERT_EQ(decoded.value().size(), 3);
        EXPECT_EQ(rlp::encode_transaction(decoded.value()[0]), legacy_bytes);
        EXPECT_EQ(rlp::encode_transaction(decoded.value()[1]), canonical);
        EXPECT_EQ(rlp::encode_transaction(decoded.value()[2]), canonical);

        auto reject = [&](byte_string const &item) {
            // Include a following transaction so decoders cannot borrow its
            // bytes.
            auto const list = rlp::encode_list2(item, wrapped);
            byte_string_view input{list};
            EXPECT_FALSE(rlp::decode_transaction_list(input).has_value());
        };
        reject(canonical);
        for (size_t length = 0; length <= canonical.size() + 1; ++length) {
            if (length != canonical.size()) {
                reject(string_frame(length, canonical));
            }
        }
        reject(rlp::encode_string2(canonical + byte_string{0x80}));
        reject(rlp::encode_string2(wrapped));
    }
}

TEST(MonadTransaction, MixedBlockReturnsCanonicalTransactionSlices)
{
    Block block;
    block.transactions = {
        Transaction{},
        test::monad_transaction_from_vector("devnet-transfer"),
        test::monad_transaction_from_vector("empty-access-list")};
    auto const encoded = rlp::encode_block(block);
    byte_string_view view{encoded};
    std::vector<byte_string_view> raw;
    auto const decoded = rlp::decode_block(view, raw);
    ASSERT_TRUE(decoded.has_value());
    EXPECT_TRUE(view.empty());
    EXPECT_EQ(decoded.value(), block);
    ASSERT_EQ(raw.size(), block.transactions.size());
    for (size_t i = 0; i < raw.size(); ++i) {
        EXPECT_EQ(raw[i], rlp::encode_transaction(block.transactions[i]));
    }
}

TEST(MonadTransaction, SdkVectorsPreserveCanonicalIdentityAndRecoverSender)
{
    for (auto const &vector : test::monad_transaction_vectors()) {
        SCOPED_TRACE(vector["name"].get<std::string>());
        auto const canonical = field(vector, "canonical");
        byte_string_view view{canonical};
        auto const decoded = rlp::decode_transaction(view);
        ASSERT_TRUE(decoded.has_value());
        ASSERT_TRUE(view.empty());
        auto const &tx = decoded.value();
        EXPECT_EQ(tx.type, TransactionType::monad);
        EXPECT_EQ(rlp::encode_transaction(tx), canonical);
        EXPECT_EQ(
            "0x" + to_hex(keccak256(canonical)),
            vector["hash"].get<std::string>());
        EXPECT_EQ(
            rlp::encode_transaction_for_signing(tx),
            field(vector, "signingPayload"));
        EXPECT_EQ(
            "0x" + to_hex(keccak256(rlp::encode_transaction_for_signing(tx))),
            vector["signingHash"].get<std::string>());
        auto const sender = recover_sender(tx);
        ASSERT_TRUE(sender.has_value());
        EXPECT_EQ("0x" + to_hex(*sender), vector["sender"].get<std::string>());

        auto const submission = field(vector, "submission");
        view = submission;
        EXPECT_FALSE(rlp::decode_transaction(view).has_value());
        EXPECT_NE(to_hex(keccak256(canonical)), to_hex(keccak256(submission)));
        for (size_t len = 0; len < canonical.size(); ++len) {
            view = byte_string_view{canonical}.substr(0, len);
            EXPECT_FALSE(rlp::decode_transaction(view).has_value());
        }
    }
}

TEST(MonadTransaction, SignatureMalleabilityIsRejectedWithoutRewritingBytes)
{
    auto const canonical =
        field(test::monad_transaction_vector("devnet-transfer"), "canonical");
    byte_string_view view{canonical};
    auto tx = rlp::decode_transaction(view).value();
    tx.sc.signature.s =
        0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141_u256 -
        tx.sc.signature.s;
    tx.sc.signature.y_parity ^= 1;
    auto const malleated = rlp::encode_transaction(tx);
    view = malleated;
    auto const decoded = rlp::decode_transaction(view);
    ASSERT_TRUE(decoded.has_value());
    EXPECT_EQ(rlp::encode_transaction(decoded.value()), malleated);
    EXPECT_FALSE(recover_sender(decoded.value()).has_value());
    EXPECT_NE(to_hex(keccak256(canonical)), to_hex(keccak256(malleated)));
}

TEST(MonadTransaction, EmptyAccessListPresenceSurvivesProjection)
{
    auto const absent =
        field(test::monad_transaction_vector("devnet-transfer"), "canonical");
    auto const empty =
        field(test::monad_transaction_vector("empty-access-list"), "canonical");
    byte_string_view absent_view{absent};
    byte_string_view empty_view{empty};
    auto const a = rlp::decode_transaction(absent_view).value();
    auto const b = rlp::decode_transaction(empty_view).value();
    EXPECT_TRUE(a.access_list.empty());
    EXPECT_TRUE(b.access_list.empty());
    EXPECT_FALSE(a.monad_access_list_present);
    EXPECT_TRUE(b.monad_access_list_present);
    EXPECT_NE(
        rlp::encode_transaction_for_signing(a),
        rlp::encode_transaction_for_signing(b));
    EXPECT_EQ(rlp::encode_transaction(a), absent);
    EXPECT_EQ(rlp::encode_transaction(b), empty);
}

TEST(MonadTransaction, RejectsMalformedFeaturesAndParentOverflow)
{
    auto const parts = split_features(
        field(test::monad_transaction_vector("devnet-transfer"), "canonical"));
    auto const &features = parts.features;
    auto const reject = [&](std::vector<byte_string> const &items,
                            std::optional<rlp::DecodeError> const expected =
                                std::nullopt) {
        expect_rejected(parts.chain, items, expected);
    };
    auto mutated = features;
    std::swap(mutated[0], mutated[1]);
    reject(mutated);
    mutated = features;
    mutated.insert(mutated.begin() + 1, mutated[0]);
    reject(mutated);
    mutated = features;
    mutated.erase(mutated.begin());
    reject(mutated);
    mutated = features;
    mutated.insert(mutated.begin() + 3, byte_string{0xc2, 0x05, 0xc0});
    reject(mutated, rlp::DecodeError::UnsupportedFeature);
    mutated = features;
    // The superseded destination, value and data keys cannot identify a CALL.
    mutated[2] = rlp::encode_list2(
        byte_string{0x03},
        rlp::encode_list2(
            byte_string{0xc2, 1, 0x80},
            byte_string{0xc2, 2, 0x80},
            byte_string{0xc2, 3, 0x80}));
    reject(mutated);
    mutated = features;
    mutated[2] = byte_string{0xc3, 0x03, 0xf8, 0xff};
    reject(mutated);
    mutated = features;
    mutated[0] = byte_string{0xc2, 0x01, 0x00};
    reject(mutated);
    // A fourth signature element and an invalid parity have distinct RLP
    // errors.
    mutated = features;
    mutated[3] = byte_string{0xc6, 0x06, 0xc4, 0x01, 0x01, 0x01, 0x01};
    reject(mutated, rlp::DecodeError::InputTooLong);
    mutated[3] = byte_string{0xc3, 0x06, 0xc1, 0x02};
    reject(mutated, rlp::DecodeError::NonCanonical);
}

TEST(MonadTransaction, SenderFeatureMustNameTheSigner)
{
    for (auto const &vector : test::monad_unauthenticated_vectors()) {
        SCOPED_TRACE(vector["name"].get<std::string>());
        auto const canonical = field(vector, "canonical");
        byte_string_view view{canonical};
        auto const decoded = rlp::decode_transaction(view);
        ASSERT_TRUE(decoded.has_value());
        auto const &tx = decoded.value();
        ASSERT_TRUE(tx.sender.has_value());
        EXPECT_EQ(
            "0x" + to_hex(*tx.sender),
            vector["declaredSender"].get<std::string>());
        EXPECT_EQ(rlp::encode_transaction(tx), canonical);
        EXPECT_EQ(
            "0x" + to_hex(keccak256(canonical)),
            vector["hash"].get<std::string>());
        auto const payload = rlp::encode_transaction_for_signing(tx);
        EXPECT_EQ(payload, field(vector, "signingPayload"));
        // The signature is valid, but SENDER names a different account.
        auto const signer = recover_address(tx.sc.signature, payload);
        ASSERT_TRUE(signer.has_value());
        EXPECT_EQ("0x" + to_hex(*signer), vector["signer"].get<std::string>());
        EXPECT_FALSE(recover_sender(tx).has_value());
    }

    // SENDER is signed: without it the payload, and so the signer, change.
    auto const tx = test::monad_transaction_from_vector("sender-transfer");
    auto stripped = tx;
    stripped.sender.reset();
    EXPECT_NE(
        rlp::encode_transaction_for_signing(stripped),
        rlp::encode_transaction_for_signing(tx));
    ASSERT_TRUE(recover_sender(tx).has_value());
    EXPECT_NE(recover_sender(stripped), recover_sender(tx));
}

TEST(MonadTransaction, RejectsMalformedSenderFeature)
{
    auto const parts = split_features(
        field(test::monad_transaction_vector("sender-transfer"), "canonical"));
    auto const &features = parts.features;
    auto const sender =
        test::monad_transaction_from_vector("sender-transfer").sender.value();
    ASSERT_EQ(
        features.back(),
        rlp::encode_list2(
            byte_string{0x0c},
            rlp::encode_string2(to_byte_string_view(sender.bytes))));
    auto const with_value = [&](byte_string const &value) {
        auto items = features;
        items.back() = rlp::encode_list2(byte_string{0x0c}, value);
        return items;
    };
    // SENDER is exactly one 20-byte string.
    expect_rejected(parts.chain, with_value(byte_string{0x80}));
    expect_rejected(
        parts.chain, with_value(rlp::encode_string2(byte_string(19, 0x11))));
    expect_rejected(
        parts.chain, with_value(rlp::encode_string2(byte_string(21, 0x11))));
    expect_rejected(
        parts.chain,
        with_value(rlp::encode_list2(rlp::encode_string2(byte_string(20, 1)))));
    // Keys stay strictly ascending, so SENDER cannot precede the fees or
    // repeat.
    auto mutated = features;
    std::swap(mutated[mutated.size() - 2], mutated.back());
    expect_rejected(parts.chain, mutated, rlp::DecodeError::NonCanonical);
    mutated = features;
    mutated.push_back(features.back());
    expect_rejected(parts.chain, mutated, rlp::DecodeError::NonCanonical);
    // FLEX_AUTH (0x0b) and AUTH_LIST_FLEX (0x0d) are not decoded yet.
    mutated = features;
    mutated.insert(mutated.end() - 1, byte_string{0xc2, 0x0b, 0xc0});
    expect_rejected(parts.chain, mutated, rlp::DecodeError::UnsupportedFeature);
    mutated = features;
    mutated.push_back(byte_string{0xc2, 0x0d, 0xc0});
    expect_rejected(parts.chain, mutated, rlp::DecodeError::UnsupportedFeature);
}

TEST(MonadTransaction, NativeReceiptUsesFourStandardFields)
{
    Receipt receipt;
    receipt.type = TransactionType::monad;
    receipt.gas_used = 21000;
    for (uint64_t const status : {0u, 1u}) {
        receipt.status = status;
        auto const encoded = rlp::encode_receipt(receipt);
        auto const gas = rlp::encode_unsigned(receipt.gas_used);
        auto const bloom = rlp::encode_bloom(receipt.bloom);
        auto const logs = rlp::encode_list2(byte_string{});
        auto const expected =
            byte_string(1, 0x40) +
            rlp::encode_list2(rlp::encode_unsigned(status), gas, bloom, logs);
        EXPECT_EQ(encoded, expected);
        byte_string_view view{encoded};
        auto const decoded = rlp::decode_receipt(view);
        ASSERT_TRUE(decoded.has_value());
        EXPECT_TRUE(view.empty());
        EXPECT_EQ(rlp::encode_receipt(decoded.value()), expected);

        auto const extra =
            byte_string(1, 0x40) +
            rlp::encode_list2(
                rlp::encode_unsigned(status), gas, bloom, logs, logs);
        view = extra;
        auto const invalid = rlp::decode_receipt(view);
        ASSERT_FALSE(invalid.has_value());
        EXPECT_EQ(invalid.error(), rlp::DecodeError::InputTooLong);
    }

    receipt.status = 2;
    auto const encoded = rlp::encode_receipt(receipt);
    byte_string_view view{encoded};
    auto const invalid = rlp::decode_receipt(view);
    ASSERT_FALSE(invalid.has_value());
    EXPECT_EQ(invalid.error(), rlp::DecodeError::NonCanonical);

    auto const post_state =
        byte_string(1, 0x40) + rlp::encode_list2(
                                   rlp::encode_string2(byte_string(32, 0x11)),
                                   rlp::encode_unsigned(receipt.gas_used),
                                   rlp::encode_bloom(receipt.bloom),
                                   rlp::encode_list2(byte_string{}));
    view = post_state;
    EXPECT_FALSE(rlp::decode_receipt(view).has_value());
}
