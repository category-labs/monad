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
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/core/ecrecover.hpp>
#include <category/execution/ethereum/core/frame.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/signature.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <optional>
#include <vector>

using namespace monad;
using namespace monad::rlp;
using namespace monad::literals;

TEST(Rlp_Transaction, DecodeEncodeAccessList)
{
    // Empty List
    monad::AccessList const a{};
    auto const encoded_access_list1 = encode_access_list(a);
    auto const empty_access_list = monad::byte_string({0xc0});
    EXPECT_EQ(encoded_access_list1, empty_access_list);

    // Simple List
    monad::AccessList b{
        {0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address,
         {0xbea34dd04b09ad3b6014251ee24578074087ee60fda8c391cf466dfe5d687d7b_bytes32}}};
    auto const encoded_access_list2 = encode_access_list(b);
    auto const access_list = monad::byte_string(
        {0xf8, 0x38, 0xf7, 0x94, 0xf8, 0x63, 0x63, 0x77, 0xb7, 0xa9, 0x98, 0xb5,
         0x1a, 0x3c, 0xf2, 0xbd, 0x71, 0x1b, 0x87, 0x0b, 0x3a, 0xb0, 0xad, 0x56,
         0xe1, 0xa0, 0xbe, 0xa3, 0x4d, 0xd0, 0x4b, 0x09, 0xad, 0x3b, 0x60, 0x14,
         0x25, 0x1e, 0xe2, 0x45, 0x78, 0x07, 0x40, 0x87, 0xee, 0x60, 0xfd, 0xa8,
         0xc3, 0x91, 0xcf, 0x46, 0x6d, 0xfe, 0x5d, 0x68, 0x7d, 0x7b});
    EXPECT_EQ(encoded_access_list2, access_list);

    byte_string_view encoded_access_list_view2{encoded_access_list2};
    auto const decoded_access_list2 =
        decode_access_list(encoded_access_list_view2);
    ASSERT_FALSE(decoded_access_list2.has_error());
    EXPECT_EQ(encoded_access_list_view2.size(), 0);

    EXPECT_EQ(decoded_access_list2.value()[0].a, b[0].a);
    EXPECT_EQ(decoded_access_list2.value()[0].keys[0], b[0].keys[0]);

    // More Complicated List
    static constexpr auto access_addr{
        0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0_address};
    static constexpr auto key1{
        0x0000000000000000000000000000000000000000000000000000000000000007_bytes32};
    static constexpr auto key2{
        0x0000000000000000000000000000000000000000000000000000000000000003_bytes32};
    static monad::AccessList const list{AccessEntry{access_addr, {key1, key2}}};
    auto const eip2930_example = monad::byte_string(
        {0xf8, 0x5b, 0xf8, 0x59, 0x94, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
         0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
         0xa0, 0xf8, 0x42, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
         0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
         0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07,
         0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
         0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
         0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03});

    auto const encoded_access_list3 = encode_access_list(list);
    EXPECT_EQ(encoded_access_list3, eip2930_example);

    byte_string_view encoded_access_list_view3{encoded_access_list3};
    auto const decoded_access_list3 =
        decode_access_list(encoded_access_list_view3);
    ASSERT_FALSE(decoded_access_list3.has_error());
    EXPECT_EQ(encoded_access_list_view3.size(), 0);

    EXPECT_EQ(decoded_access_list3.value()[0].a, list[0].a);
    EXPECT_EQ(decoded_access_list3.value()[0].keys, list[0].keys);
}

TEST(Rlp_Transaction, EncodeAccessListMultipleEntry)
{
    auto const access_list = AccessList{
        AccessEntry{
            .a = 0xcccccccccccccccccccccccccccccccccccccccc_address,
            .keys =
                {0x000000000000000000000000000000000000000000000000000000000000ce11_bytes32}},
        AccessEntry{
            .a = 0xcccccccccccccccccccccccccccccccccccccccf_address,
            .keys = {
                0x00000000000000000000000000000000000000000000000000000000000060a7_bytes32}}};
    auto const expected = byte_string{
        0xf8, 0x70, 0xf7, 0x94, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xe1, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xce, 0x11, 0xf7, 0x94,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcf, 0xe1, 0xa0, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x60, 0xa7};
    EXPECT_EQ(encode_access_list(access_list), expected);
}

// Example data from: EIP-155
TEST(Rlp_Transaction, DecodeEncodeLegacy)
{

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};

    monad::Transaction const t{
        .sc = {.signature = {.r = r, .s = s}}, // no chain_id in legacy txs
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr};
    monad::byte_string const legacy_transaction{
        0xf8, 0x6c, 0x09, 0x85, 0x04, 0xa8, 0x17, 0xc8, 0x00, 0x82, 0x52,
        0x08, 0x94, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x88, 0x0d, 0xe0, 0xb6, 0xb3, 0xa7, 0x64, 0x00, 0x00, 0x80, 0x1b,
        0xa0, 0x28, 0xef, 0x61, 0x34, 0x0b, 0xd9, 0x39, 0xbc, 0x21, 0x95,
        0xfe, 0x53, 0x75, 0x67, 0x86, 0x60, 0x03, 0xe1, 0xa1, 0x5d, 0x3c,
        0x71, 0xff, 0x63, 0xe1, 0x59, 0x06, 0x20, 0xaa, 0x63, 0x62, 0x76,
        0xa0, 0x67, 0xcb, 0xe9, 0xd8, 0x99, 0x7f, 0x76, 0x1a, 0xec, 0xb7,
        0x03, 0x30, 0x4b, 0x38, 0x00, 0xcc, 0xf5, 0x55, 0xc9, 0xf3, 0xdc,
        0x64, 0x21, 0x4b, 0x29, 0x7f, 0xb1, 0x96, 0x6a, 0x3b, 0x6d, 0x83};
    auto const legacy_rlp_transaction = encode_transaction(t);
    EXPECT_EQ(legacy_rlp_transaction, legacy_transaction);

    byte_string_view encoded_transaction_view{legacy_rlp_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);

    EXPECT_EQ(decoded_transaction.value().nonce, t.nonce);
    EXPECT_EQ(decoded_transaction.value().max_fee_per_gas, t.max_fee_per_gas);
    EXPECT_EQ(decoded_transaction.value().gas_limit, t.gas_limit);
    EXPECT_EQ(decoded_transaction.value().value, t.value);
    EXPECT_EQ(*decoded_transaction.value().to, *t.to);
    EXPECT_EQ(decoded_transaction.value().to.value(), t.to.value());
    EXPECT_EQ(decoded_transaction.value().sc.signature.r, t.sc.signature.r);
    EXPECT_EQ(decoded_transaction.value().sc.signature.s, t.sc.signature.s);
}

TEST(Rlp_Transaction, DecodeEncodeLegacyNoTo)
{

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};

    monad::Transaction const t{
        .sc = {.signature = {.r = r, .s = s}}, // no chain_id in legacy txs
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value};

    auto const legacy_rlp_transaction = encode_transaction(t);

    byte_string_view encoded_transaction_view{legacy_rlp_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);

    EXPECT_EQ(decoded_transaction.value().nonce, t.nonce);
    EXPECT_EQ(decoded_transaction.value().max_fee_per_gas, t.max_fee_per_gas);
    EXPECT_EQ(decoded_transaction.value().gas_limit, t.gas_limit);
    EXPECT_EQ(decoded_transaction.value().value, t.value);
    EXPECT_EQ(decoded_transaction.value().to.has_value(), false);
    EXPECT_EQ(decoded_transaction.value().sc.signature.r, t.sc.signature.r);
    EXPECT_EQ(decoded_transaction.value().sc.signature.s, t.sc.signature.s);
}

TEST(Rlp_Transaction, EncodeEip155)
{

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};

    monad::Transaction const t{
        .sc = {.signature = {.r = r, .s = s}, .chain_id = 5}, // Goerli
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr};
    monad::byte_string const eip155_transaction{
        0xf8, 0x6c, 0x09, 0x85, 0x04, 0xa8, 0x17, 0xc8, 0x00, 0x82, 0x52,
        0x08, 0x94, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x88, 0x0d, 0xe0, 0xb6, 0xb3, 0xa7, 0x64, 0x00, 0x00, 0x80, 0x2d,
        0xa0, 0x28, 0xef, 0x61, 0x34, 0x0b, 0xd9, 0x39, 0xbc, 0x21, 0x95,
        0xfe, 0x53, 0x75, 0x67, 0x86, 0x60, 0x03, 0xe1, 0xa1, 0x5d, 0x3c,
        0x71, 0xff, 0x63, 0xe1, 0x59, 0x06, 0x20, 0xaa, 0x63, 0x62, 0x76,
        0xa0, 0x67, 0xcb, 0xe9, 0xd8, 0x99, 0x7f, 0x76, 0x1a, 0xec, 0xb7,
        0x03, 0x30, 0x4b, 0x38, 0x00, 0xcc, 0xf5, 0x55, 0xc9, 0xf3, 0xdc,
        0x64, 0x21, 0x4b, 0x29, 0x7f, 0xb1, 0x96, 0x6a, 0x3b, 0x6d, 0x83};
    auto const eip155_rlp_transaction = encode_transaction(t);
    EXPECT_EQ(eip155_rlp_transaction, eip155_transaction);

    byte_string_view encoded_transaction_view{eip155_rlp_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);

    EXPECT_EQ(decoded_transaction.value().nonce, t.nonce);
    EXPECT_EQ(decoded_transaction.value().max_fee_per_gas, t.max_fee_per_gas);
    EXPECT_EQ(decoded_transaction.value().gas_limit, t.gas_limit);
    EXPECT_EQ(decoded_transaction.value().value, t.value);
    EXPECT_EQ(*decoded_transaction.value().to, *t.to);
    EXPECT_EQ(decoded_transaction.value().to.value(), t.to.value());
    EXPECT_EQ(decoded_transaction.value().sc.signature.r, t.sc.signature.r);
    EXPECT_EQ(decoded_transaction.value().sc.signature.s, t.sc.signature.s);
    EXPECT_EQ(*decoded_transaction.value().sc.chain_id, *t.sc.chain_id);
    EXPECT_EQ(
        decoded_transaction.value().sc.chain_id.value(), t.sc.chain_id.value());
}

TEST(Rlp_Transaction, EncodeEip2930)
{

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto access_addr{
        0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};
    static constexpr auto key1{
        0x0000000000000000000000000000000000000000000000000000000000000007_bytes32};
    static constexpr auto key2{
        0x0000000000000000000000000000000000000000000000000000000000000003_bytes32};
    static monad::AccessList const a{AccessEntry{access_addr, {key1, key2}}};

    monad::Transaction const t{
        .sc = {.signature = {.r = r, .s = s}, .chain_id = 3}, // Ropsten
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr,
        .type = monad::TransactionType::eip2930,
        .access_list = a};
    monad::byte_string const eip2930_transaction{
        0x01, 0xf8, 0xca, 0x03, 0x09, 0x85, 0x04, 0xa8, 0x17, 0xc8, 0x00, 0x82,
        0x52, 0x08, 0x94, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x88,
        0x0d, 0xe0, 0xb6, 0xb3, 0xa7, 0x64, 0x00, 0x00, 0x80,

        0xf8, 0x5b, 0xf8, 0x59, 0x94, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
        0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
        0xa0, 0xf8, 0x42, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07,
        0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03,

        0x80, 0xa0, 0x28, 0xef, 0x61, 0x34, 0x0b, 0xd9, 0x39, 0xbc, 0x21, 0x95,
        0xfe, 0x53, 0x75, 0x67, 0x86, 0x60, 0x03, 0xe1, 0xa1, 0x5d, 0x3c, 0x71,
        0xff, 0x63, 0xe1, 0x59, 0x06, 0x20, 0xaa, 0x63, 0x62, 0x76, 0xa0, 0x67,
        0xcb, 0xe9, 0xd8, 0x99, 0x7f, 0x76, 0x1a, 0xec, 0xb7, 0x03, 0x30, 0x4b,
        0x38, 0x00, 0xcc, 0xf5, 0x55, 0xc9, 0xf3, 0xdc, 0x64, 0x21, 0x4b, 0x29,
        0x7f, 0xb1, 0x96, 0x6a, 0x3b, 0x6d, 0x83};
    auto const eip2930_rlp_transaction = monad::rlp::encode_transaction(t);
    EXPECT_EQ(eip2930_rlp_transaction, eip2930_transaction);

    byte_string_view encoded_transaction_view{eip2930_rlp_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);

    EXPECT_EQ(decoded_transaction.value().nonce, t.nonce);
    EXPECT_EQ(decoded_transaction.value().max_fee_per_gas, t.max_fee_per_gas);
    EXPECT_EQ(decoded_transaction.value().gas_limit, t.gas_limit);
    EXPECT_EQ(decoded_transaction.value().value, t.value);
    EXPECT_EQ(*decoded_transaction.value().to, *t.to);
    EXPECT_EQ(decoded_transaction.value().to.value(), t.to.value());
    EXPECT_EQ(decoded_transaction.value().sc.signature.r, t.sc.signature.r);
    EXPECT_EQ(decoded_transaction.value().sc.signature.s, t.sc.signature.s);
    EXPECT_EQ(*decoded_transaction.value().sc.chain_id, *t.sc.chain_id);
    EXPECT_EQ(
        decoded_transaction.value().sc.chain_id.value(), t.sc.chain_id.value());
    EXPECT_EQ(decoded_transaction.value().type, t.type);

    EXPECT_EQ(
        decoded_transaction.value().access_list.size(), t.access_list.size());

    for (size_t i = 0u; i < t.access_list.size(); ++i) {
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].a, t.access_list[i].a);
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].keys.size(),
            t.access_list[i].keys.size());
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].keys,
            t.access_list[i].keys);
    }
}

TEST(Rlp_Transaction, EncodeEip1559TrueParity)
{

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto tip{4'000'000'000};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};
    static monad::AccessList const a{};

    monad::Transaction const t{
        .sc =
            {
                .signature = {.r = r, .s = s, .y_parity = true},
                .chain_id = 137,
            }, // Polygon
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr,
        .type = monad::TransactionType::eip1559,
        .access_list = a,
        .max_priority_fee_per_gas = tip};
    monad::byte_string const eip1559_transaction{
        0x02, 0xf8, 0x74, 0x81, 0x89, 0x09, 0x84, 0xee, 0x6b, 0x28, 0x00, 0x85,
        0x04, 0xa8, 0x17, 0xc8, 0x00, 0x82, 0x52, 0x08, 0x94, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x88, 0x0d, 0xe0, 0xb6, 0xb3, 0xa7, 0x64,
        0x00, 0x00, 0x80, 0xc0,

        0x01, 0xa0, 0x28, 0xef, 0x61, 0x34, 0x0b, 0xd9, 0x39, 0xbc, 0x21, 0x95,
        0xfe, 0x53, 0x75, 0x67, 0x86, 0x60, 0x03, 0xe1, 0xa1, 0x5d, 0x3c, 0x71,
        0xff, 0x63, 0xe1, 0x59, 0x06, 0x20, 0xaa, 0x63, 0x62, 0x76, 0xa0, 0x67,
        0xcb, 0xe9, 0xd8, 0x99, 0x7f, 0x76, 0x1a, 0xec, 0xb7, 0x03, 0x30, 0x4b,
        0x38, 0x00, 0xcc, 0xf5, 0x55, 0xc9, 0xf3, 0xdc, 0x64, 0x21, 0x4b, 0x29,
        0x7f, 0xb1, 0x96, 0x6a, 0x3b, 0x6d, 0x83};
    auto const eip1559_rlp_transaction = monad::rlp::encode_transaction(t);
    EXPECT_EQ(eip1559_rlp_transaction, eip1559_transaction);

    byte_string_view encoded_transaction_view{eip1559_rlp_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);

    EXPECT_EQ(decoded_transaction.value().nonce, t.nonce);
    EXPECT_EQ(decoded_transaction.value().max_fee_per_gas, t.max_fee_per_gas);
    EXPECT_EQ(decoded_transaction.value().gas_limit, t.gas_limit);
    EXPECT_EQ(decoded_transaction.value().value, t.value);
    EXPECT_EQ(*decoded_transaction.value().to, *t.to);
    EXPECT_EQ(decoded_transaction.value().to.value(), t.to.value());
    EXPECT_EQ(decoded_transaction.value().sc.signature.r, t.sc.signature.r);
    EXPECT_EQ(decoded_transaction.value().sc.signature.s, t.sc.signature.s);
    EXPECT_EQ(*decoded_transaction.value().sc.chain_id, *t.sc.chain_id);
    EXPECT_EQ(
        decoded_transaction.value().sc.chain_id.value(), t.sc.chain_id.value());
    EXPECT_EQ(decoded_transaction.value().type, t.type);
    EXPECT_EQ(
        decoded_transaction.value().max_priority_fee_per_gas,
        t.max_priority_fee_per_gas);

    EXPECT_EQ(
        decoded_transaction.value().access_list.size(), t.access_list.size());
    for (size_t i = 0u; i < t.access_list.size(); ++i) {
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].a, t.access_list[i].a);
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].keys.size(),
            t.access_list[i].keys.size());
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].keys,
            t.access_list[i].keys);
    }
}

TEST(Rlp_Transaction, EncodeEip1559FalseParity)
{

    static constexpr auto price{20'000'000'000};
    static constexpr auto value{0xde0b6b3a7640000_u256};
    static constexpr auto tip{4'000'000'000};
    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};
    static monad::AccessList const a{};

    monad::Transaction const t{
        .sc =
            {
                .signature = {.r = r, .s = s, .y_parity = false},
                .chain_id = 137,
            }, // Polygon
        .nonce = 9,
        .max_fee_per_gas = price,
        .gas_limit = 21'000,
        .value = value,
        .to = to_addr,
        .type = monad::TransactionType::eip1559,
        .access_list = a,
        .max_priority_fee_per_gas = tip};
    monad::byte_string const eip1559_transaction{
        0x02, 0xf8, 0x74, 0x81, 0x89, 0x09, 0x84, 0xee, 0x6b, 0x28, 0x00, 0x85,
        0x04, 0xa8, 0x17, 0xc8, 0x00, 0x82, 0x52, 0x08, 0x94, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35, 0x35,
        0x35, 0x35, 0x35, 0x35, 0x35, 0x88, 0x0d, 0xe0, 0xb6, 0xb3, 0xa7, 0x64,
        0x00, 0x00, 0x80, 0xc0,

        0x80, 0xa0, 0x28, 0xef, 0x61, 0x34, 0x0b, 0xd9, 0x39, 0xbc, 0x21, 0x95,
        0xfe, 0x53, 0x75, 0x67, 0x86, 0x60, 0x03, 0xe1, 0xa1, 0x5d, 0x3c, 0x71,
        0xff, 0x63, 0xe1, 0x59, 0x06, 0x20, 0xaa, 0x63, 0x62, 0x76, 0xa0, 0x67,
        0xcb, 0xe9, 0xd8, 0x99, 0x7f, 0x76, 0x1a, 0xec, 0xb7, 0x03, 0x30, 0x4b,
        0x38, 0x00, 0xcc, 0xf5, 0x55, 0xc9, 0xf3, 0xdc, 0x64, 0x21, 0x4b, 0x29,
        0x7f, 0xb1, 0x96, 0x6a, 0x3b, 0x6d, 0x83};
    auto const eip1559_rlp_transaction = monad::rlp::encode_transaction(t);
    EXPECT_EQ(eip1559_rlp_transaction, eip1559_transaction);

    byte_string_view encoded_transaction_view{eip1559_rlp_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);

    EXPECT_EQ(decoded_transaction.value().nonce, t.nonce);
    EXPECT_EQ(decoded_transaction.value().max_fee_per_gas, t.max_fee_per_gas);
    EXPECT_EQ(decoded_transaction.value().gas_limit, t.gas_limit);
    EXPECT_EQ(decoded_transaction.value().value, t.value);
    EXPECT_EQ(*decoded_transaction.value().to, *t.to);
    EXPECT_EQ(decoded_transaction.value().to.value(), t.to.value());
    EXPECT_EQ(decoded_transaction.value().sc.signature.r, t.sc.signature.r);
    EXPECT_EQ(decoded_transaction.value().sc.signature.s, t.sc.signature.s);
    EXPECT_EQ(*decoded_transaction.value().sc.chain_id, *t.sc.chain_id);
    EXPECT_EQ(
        decoded_transaction.value().sc.chain_id.value(), t.sc.chain_id.value());
    EXPECT_EQ(decoded_transaction.value().type, t.type);
    EXPECT_EQ(
        decoded_transaction.value().max_priority_fee_per_gas,
        t.max_priority_fee_per_gas);

    EXPECT_EQ(
        decoded_transaction.value().access_list.size(), t.access_list.size());
    for (size_t i = 0u; i < t.access_list.size(); ++i) {
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].a, t.access_list[i].a);
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].keys.size(),
            t.access_list[i].keys.size());
        EXPECT_EQ(
            decoded_transaction.value().access_list[i].keys,
            t.access_list[i].keys);
    }
}

TEST(Rlp_Transaction, IntTypeMismatchRegression)
{

    static constexpr auto to_addr{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};

    // Use a 72 bit chain ID!
    auto const bad_chain_id =
        std::make_optional<uint256_t>(0xFFFFFFFFFFFFFFFFFF_u256);
    Transaction const legacy_tx{
        .sc = {.signature = {.r = r, .s = s}, .chain_id = bad_chain_id},
        .nonce = 9,
        .max_fee_per_gas = 20'000'000'000,
        .gas_limit = 21'000,
        .value = 0xde0b6b3a7640000_u256,
        .to = to_addr};

    auto const legacy_rlp_tx = encode_transaction(legacy_tx);
    byte_string_view encoded_tx_view{legacy_rlp_tx};
    auto const decoded_tx = decode_transaction(encoded_tx_view);

    ASSERT_FALSE(decoded_tx.has_error());
    EXPECT_EQ(decoded_tx.value(), legacy_tx);
}

TEST(Rlp_Transaction, ParseListMetadataLengthOverflow)
{
    byte_string const input{
        0x04, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x3d, 0x80,
        0x7a, 0x04, 0x80, 0x80, 0x5b, 0x95, 0x95, 0x95, 0x04, 0x00, 0x00, 0x00,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xdf, 0xff, 0xff, 0xfe, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xf7, 0x94, 0x00, 0x29,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0x0d, 0x93, 0x44, 0x00, 0xc0};
    byte_string_view enc{input};
    auto const result = decode_transaction(enc);
    EXPECT_TRUE(result.has_error());
}

TEST(Rlp_Transaction, DecodeEip4844BlobHashListTrailingBytes)
{
    // Builds a type-3 transaction whose blob_versioned_hashes list contains
    // one well-formed hash followed by `trailing`, which is appended raw to
    // the list body. Anything 1-31 bytes long is too short to be a bytes32
    // and must be rejected, not skipped.
    auto const encode_blob_tx = [](byte_string const &trailing) {
        byte_string const hashes =
            encode_bytes32(
                0x0101010101010101010101010101010101010101010101010101010101010101_bytes32) +
            trailing;
        return byte_string{0x03} +
               encode_list2(
                   encode_unsigned(1u), // chain_id
                   encode_unsigned(0u), // nonce
                   encode_unsigned(1u), // max_priority_fee_per_gas
                   encode_unsigned(1u), // max_fee_per_gas
                   encode_unsigned(21'000u), // gas_limit
                   encode_address(
                       0x3535353535353535353535353535353535353535_address),
                   encode_unsigned(0u), // value
                   encode_string2(byte_string{}), // data
                   encode_access_list({}),
                   encode_unsigned(1u), // max_fee_per_blob_gas
                   encode_list2(hashes),
                   encode_unsigned(0u), // y_parity
                   encode_unsigned(1u), // r
                   encode_unsigned(1u)); // s
    };

    {
        auto const good = encode_blob_tx({});
        byte_string_view enc{good};
        auto const result = decode_transaction(enc);
        ASSERT_FALSE(result.has_error());
        EXPECT_EQ(result.value().blob_versioned_hashes.size(), 1u);
    }
    // Both ends of the 1-31 byte range: a single-byte RLP string, and a
    // 30-byte RLP string (31 bytes encoded).
    for (auto const &trailing :
         {byte_string{0x01}, encode_string2(byte_string(30, 0x01))}) {
        auto const bad = encode_blob_tx(trailing);
        byte_string_view enc{bad};
        auto const result = decode_transaction(enc);
        EXPECT_TRUE(result.has_error()) << trailing.size();
    }
}

TEST(Rlp_Transaction, DecodeEip2718Empty)
{
    {
        byte_string_view enc{};
        auto const result = decode_transaction_eip2718(enc);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InputTooShort);
    }

    {
        byte_string const body{0xc1, 0x80};
        byte_string_view enc{body};
        auto const result = decode_transaction_list(enc, nullptr);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InputTooShort);
    }
}

TEST(Rlp_Transaction, DecodeEip2718TrailingBytes)
{
    Transaction const t{
        .sc = {.signature = {.r = 1, .s = 1, .y_parity = false}, .chain_id = 1},
        .nonce = 0,
        .max_fee_per_gas = 1,
        .gas_limit = 21'000,
        .value = 0,
        .to = 0x3535353535353535353535353535353535353535_address,
        .type = TransactionType::eip1559,
        .max_priority_fee_per_gas = 1};
    auto const encoded = encode_transaction(t);
    ASSERT_EQ(encoded[0], 0x02);

    // Extra RLP item inside the transaction list, after `s`.
    {
        byte_string_view payload_view{encoded};
        payload_view.remove_prefix(1);
        auto const payload = parse_list_metadata(payload_view);
        ASSERT_FALSE(payload.has_error());
        auto const bad =
            byte_string{0x02} +
            encode_list2(byte_string{payload.value()} + encode_unsigned(1u));
        byte_string_view enc{bad};
        auto const result = decode_transaction_eip2718(enc);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InputTooLong);
    }

    // Bytes after the envelope. Unlike a legacy transaction, whose list is
    // followed directly by the next transaction in a block body, a typed
    // transaction is always isolated by its string wrapper, so the envelope
    // must be the whole input.
    {
        auto const bad = encoded + byte_string{0xde, 0xad};
        byte_string_view enc{bad};
        auto const result = decode_transaction_eip2718(enc);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InputTooLong);
    }

    // The same garbage inside the block body's string wrapper.
    {
        auto const body =
            encode_list2(encode_string2(encoded + byte_string{0xde, 0xad}));
        byte_string_view enc{body};
        auto const result = decode_transaction_list(enc, nullptr);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InputTooLong);
    }
}

TEST(Rlp_Transaction, DecodeEip2718TypeZero)
{
    Transaction const t{
        .sc = {.signature = {.r = 1, .s = 1, .y_parity = false}, .chain_id = 1},
        .nonce = 0,
        .max_fee_per_gas = 1,
        .gas_limit = 21'000,
        .value = 0,
        .to = 0x3535353535353535353535353535353535353535_address,
        .type = TransactionType::eip2930,
        .access_list = {AccessEntry{
            0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0_address, {}}}};
    auto encoded = encode_transaction(t);
    ASSERT_EQ(encoded[0], 0x01);
    encoded[0] = 0x00;

    {
        byte_string_view enc{encoded};
        auto const result = decode_transaction(enc);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InvalidTxnType);
    }

    {
        auto const body = encode_list2(encode_string2(encoded));
        byte_string_view enc{body};
        auto const result = decode_transaction_list(enc, nullptr);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InvalidTxnType);
    }
}

TEST(Rlp_Transaction, DecodeLegacyInvalidV)
{
    auto const encode_legacy_tx = [](uint256_t const &v) {
        return encode_list2(
            encode_unsigned(0u), // nonce
            encode_unsigned(1u), // gas_price
            encode_unsigned(21'000u), // gas_limit
            encode_address(0x3535353535353535353535353535353535353535_address),
            encode_unsigned(0u), // value
            encode_string2(byte_string{}), // data
            encode_unsigned(v),
            encode_unsigned(1u), // r
            encode_unsigned(1u)); // s
    };

    for (auto const &v : {0_u256, 1_u256, 26_u256, 29_u256, 34_u256}) {
        auto const tx = encode_legacy_tx(v);
        byte_string_view enc{tx};
        auto const result = decode_transaction(enc);
        ASSERT_TRUE(result.has_error()) << to_string(v);
        EXPECT_EQ(result.error(), DecodeError::NonCanonical);
    }

    for (auto const &v :
         {27_u256,
          28_u256,
          35_u256,
          36_u256,
          37_u256,
          std::numeric_limits<uint256_t>::max()}) {
        auto const tx = encode_legacy_tx(v);
        byte_string_view enc{tx};
        auto const result = decode_transaction(enc);
        ASSERT_FALSE(result.has_error()) << to_string(v);
        EXPECT_EQ(encode_transaction(result.value()), tx) << to_string(v);
    }
}

TEST(Rlp_Transaction, DecodeEncodeEip8141)
{
    // ethereum/execution-specs tests-bogota-devnet@v2.0.0,
    // eip8141_frame_transactions/static_validity/signature_constraints,
    // case secp256k1_digest_entry.
    auto const eip8141_transaction =
        0x06f8fa01c08094f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffcfce010380c8830186a083061a808080f8c4f85a0194f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff80b841018dac9bc36d72da081b2c38c6b8f5743bbe9a7cdea8ba22063ea94392e62e81ef14b6d75fced9fb24056314fd0d90cc2c01c12204d926e4fbeaddc7f1a4fc4c12f8660180a00101010101010101010101010101010101010101010101010101010101010101b841014633291736e0096674f81b60da784d2ccaf2ac1faa1e857b1e414481b895800e0b6118be709791a60743293c724069b158cdc586921eb951b88f82fa097a3a0aca880de0b6b3a764000080c0_bytes;
    static constexpr auto sender{
        0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff_address};
    static constexpr auto r{
        0x8dac9bc36d72da081b2c38c6b8f5743bbe9a7cdea8ba22063ea94392e62e81ef_u256};
    static constexpr auto s{
        0x14b6d75fced9fb24056314fd0d90cc2c01c12204d926e4fbeaddc7f1a4fc4c12_u256};

    Transaction const t{
        .sc = {.chain_id = 1},
        .type = TransactionType::eip8141,
        .frame = {
            .sender = sender,
            .frames = {Frame{
                .mode = FrameMode::Verify,
                .flags = frame_flags::APPROVE_PAYMENT |
                         frame_flags::APPROVE_EXECUTION,
                .execution_gas_limit = 100'000,
                .state_gas_limit = 400'000}},
            .signatures =
                {FrameSignature{
                     .scheme = FrameSignatureScheme::Secp256k1,
                     .signer = byte_string{to_byte_string_view(sender.bytes)},
                     .signature =
                         0x018dac9bc36d72da081b2c38c6b8f5743bbe9a7cdea8ba22063ea94392e62e81ef14b6d75fced9fb24056314fd0d90cc2c01c12204d926e4fbeaddc7f1a4fc4c12_bytes},
                 FrameSignature{
                     .scheme = FrameSignatureScheme::Secp256k1,
                     .message =
                         0x0101010101010101010101010101010101010101010101010101010101010101_bytes32,
                     .signature =
                         0x014633291736e0096674f81b60da784d2ccaf2ac1faa1e857b1e414481b895800e0b6118be709791a60743293c724069b158cdc586921eb951b88f82fa097a3a0a_bytes}},
            .max_fee = 1'000'000'000'000'000'000}};

    EXPECT_EQ(encode_transaction(t), eip8141_transaction);
    EXPECT_EQ(
        to_bytes(keccak256(eip8141_transaction)),
        0x638f9b6560122f40584c561019751b440c884c9a50299e62961852d2cff04e93_bytes32);

    byte_string_view encoded_transaction_view{eip8141_transaction};
    auto const decoded_transaction =
        decode_transaction(encoded_transaction_view);
    ASSERT_FALSE(decoded_transaction.has_error());
    EXPECT_EQ(encoded_transaction_view.size(), 0);
    EXPECT_EQ(decoded_transaction.value(), t);

    // The first signature is the sender's, over the signing hash.
    auto const signing_encoding = encode_transaction_for_signing(t);
    EXPECT_EQ(
        to_bytes(keccak256(signing_encoding)),
        0x5341ed64702611c8c06c7de99f0db277fb54651bf85d3bdb49a54765bbae2b00_bytes32);
    EXPECT_EQ(
        recover_address(
            Secp256k1Signature{.r = r, .s = s, .y_parity = 1},
            signing_encoding),
        sender);
}

TEST(Rlp_Transaction, EncodeEip8141ForSigning)
{
    static constexpr auto sender{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto digest{
        0x0101010101010101010101010101010101010101010101010101010101010101_bytes32};
    byte_string const signer{to_byte_string_view(sender.bytes)};

    Transaction const t{
        .sc = {.chain_id = 1},
        .nonce = 7,
        .type = TransactionType::eip8141,
        .max_priority_fee_per_gas = 2,
        .frame = {
            .sender = sender,
            .frames = {Frame{.mode = FrameMode::Sender}},
            .signatures =
                {FrameSignature{
                     .scheme = FrameSignatureScheme::Secp256k1,
                     .signer = signer,
                     .signature = byte_string(65, 0xaa)},
                 FrameSignature{
                     .scheme = FrameSignatureScheme::P256,
                     .signer = signer,
                     .message = digest,
                     .signature = byte_string(128, 0xbb)},
                 FrameSignature{.scheme = FrameSignatureScheme::Arbitrary}},
            .max_fee = 3}};

    auto const encode = [&](byte_string const &first,
                            byte_string const &second,
                            byte_string const &third) {
        return byte_string{0x06} +
               encode_list2(
                   encode_unsigned(1u), // chain_id
                   encode_list2(byte_string{}), // nonce_keys
                   encode_unsigned(7u), // nonce
                   encode_address(sender),
                   encode_list2(encode_list2(
                       encode_unsigned(2u), // mode
                       encode_unsigned(0u), // flags
                       encode_string2(byte_string{}), // to
                       encode_list2(encode_unsigned(0u), encode_unsigned(0u)),
                       encode_unsigned(0u), // value
                       encode_string2(byte_string{}))), // data
                   encode_list2(
                       encode_list2(
                           encode_unsigned(1u),
                           encode_string2(signer),
                           encode_string2(byte_string{}),
                           first),
                       encode_list2(
                           encode_unsigned(2u),
                           encode_string2(signer),
                           encode_bytes32(digest),
                           second),
                       encode_list2(
                           encode_unsigned(0u),
                           encode_string2(byte_string{}),
                           encode_string2(byte_string{}),
                           third)),
                   encode_list2(encode_unsigned(3u), encode_unsigned(2u)),
                   encode_list2(byte_string{})); // blob_versioned_hashes
    };

    EXPECT_EQ(
        encode_transaction(t),
        encode(
            encode_string2(byte_string(65, 0xaa)),
            encode_string2(byte_string(128, 0xbb)),
            encode_string2(byte_string{})));

    // A signature over the signing hash is replaced by its length; one over
    // an explicit digest is kept.
    EXPECT_EQ(
        encode_transaction_for_signing(t),
        encode(
            encode_unsigned(65u),
            encode_string2(byte_string(128, 0xbb)),
            encode_unsigned(0u)));
}

TEST(Rlp_Transaction, DecodeEncodeEip8141AllFields)
{
    static constexpr auto sender{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto target{
        0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0_address};

    Transaction const t{
        .sc = {.chain_id = std::numeric_limits<uint64_t>::max()},
        .nonce = std::numeric_limits<uint64_t>::max(),
        .type = TransactionType::eip8141,
        .max_priority_fee_per_gas = 1'000'000'000,
        .blob_versioned_hashes =
            {0x0100000000000000000000000000000000000000000000000000000000000001_bytes32,
             0x0100000000000000000000000000000000000000000000000000000000000002_bytes32},
        .frame = {
            .nonce_keys = {1, std::numeric_limits<uint256_t>::max()},
            .sender = sender,
            .frames =
                {Frame{
                     .mode = FrameMode::Verify,
                     .flags = frame_flags::APPROVE_EXECUTION,
                     .execution_gas_limit = 100'000},
                 Frame{
                     .mode = FrameMode::Verify,
                     .flags = frame_flags::APPROVE_PAYMENT,
                     .to = target,
                     .execution_gas_limit = 100'000},
                 Frame{
                     .mode = FrameMode::Default,
                     .to = target,
                     .execution_gas_limit = 1,
                     .state_gas_limit = 2,
                     .data = byte_string{0xde, 0xad}},
                 Frame{
                     .mode = FrameMode::Sender,
                     .flags = frame_flags::ATOMIC_BATCH,
                     .to = target,
                     .execution_gas_limit =
                         std::numeric_limits<uint64_t>::max(),
                     .state_gas_limit = std::numeric_limits<uint64_t>::max(),
                     .value = std::numeric_limits<uint256_t>::max(),
                     .data = byte_string(60, 0x01)},
                 Frame{.mode = FrameMode::Sender},
                 Frame{.mode = FrameMode::Assert, .to = target}},
            .signatures =
                {FrameSignature{
                     .scheme = FrameSignatureScheme::Secp256k1,
                     .signer = byte_string{to_byte_string_view(sender.bytes)},
                     .signature = byte_string(65, 0xaa)},
                 FrameSignature{
                     .scheme = FrameSignatureScheme::P256,
                     .signer = byte_string{to_byte_string_view(target.bytes)},
                     .message =
                         0x0101010101010101010101010101010101010101010101010101010101010101_bytes32,
                     .signature = byte_string(128, 0xbb)},
                 FrameSignature{
                     .scheme = FrameSignatureScheme::Arbitrary,
                     .signature = byte_string(2'420, 0xcc)}},
            .max_fee = std::numeric_limits<uint256_t>::max()}};

    auto const encoded = encode_transaction(t);
    ASSERT_EQ(encoded[0], 0x06);

    {
        byte_string_view enc{encoded};
        auto const result = decode_transaction(enc);
        ASSERT_FALSE(result.has_error());
        EXPECT_EQ(enc.size(), 0);
        EXPECT_EQ(result.value(), t);
    }

    // In a block body a typed transaction is wrapped in a string.
    {
        auto const body = encode_list2(encode_string2(encoded));
        byte_string_view enc{body};
        std::vector<byte_string_view> raw_transactions;
        auto const result =
            decode_transaction_list(enc, std::ref(raw_transactions));
        ASSERT_FALSE(result.has_error());
        ASSERT_EQ(result.value().size(), 1u);
        EXPECT_EQ(result.value()[0], t);
        ASSERT_EQ(raw_transactions.size(), 1u);
        EXPECT_EQ(raw_transactions[0], byte_string_view{encoded});
    }
}

TEST(Rlp_Transaction, DecodeEip8141Invalid)
{
    static constexpr auto sender{
        0x3535353535353535353535353535353535353535_address};
    static byte_string const empty_list{0xc0};

    auto const encode_gas_limits = [](uint256_t const &execution,
                                      uint256_t const &state) {
        return encode_list2(encode_unsigned(execution), encode_unsigned(state));
    };
    auto const encode_frame = [](unsigned const mode,
                                 unsigned const flags,
                                 byte_string const &gas_limits,
                                 byte_string const &trailing = {}) {
        return encode_list2(
            encode_unsigned(mode),
            encode_unsigned(flags),
            encode_string2(byte_string{}), // to
            gas_limits,
            encode_unsigned(0u), // value
            encode_string2(byte_string{}), // data
            trailing);
    };
    auto const encode_signature = [](unsigned const scheme,
                                     byte_string const &message,
                                     byte_string const &trailing = {}) {
        return encode_list2(
            encode_unsigned(scheme),
            encode_string2(byte_string{}), // signer
            encode_string2(message),
            encode_string2(byte_string{}), // signature
            trailing);
    };
    auto const encode_fees = [](byte_string const &trailing = {}) {
        return encode_list2(
            encode_unsigned(1u), // max_fee
            encode_unsigned(1u), // max_priority_fee_per_gas
            trailing);
    };

    struct Fields
    {
        byte_string type{0x06};
        byte_string chain_id{encode_unsigned(1u)};
        byte_string nonce_keys{empty_list};
        byte_string frames{};
        byte_string signatures{};
        byte_string fees{};
        byte_string blob_versioned_hashes{empty_list};
        byte_string trailing{};
    };

    auto const good_frame = encode_frame(1, 3, encode_gas_limits(1, 1));
    auto const good_signature = encode_signature(0, {});
    auto const encode_frame_tx = [&](Fields const &fields) {
        return fields.type +
               encode_list2(
                   fields.chain_id,
                   fields.nonce_keys,
                   encode_unsigned(0u), // nonce
                   encode_address(sender),
                   encode_list2(
                       fields.frames.empty() ? good_frame : fields.frames),
                   encode_list2(
                       fields.signatures.empty() ? good_signature
                                                 : fields.signatures),
                   fields.fees.empty() ? encode_fees() : fields.fees,
                   fields.blob_versioned_hashes,
                   fields.trailing);
    };

    {
        auto const good = encode_frame_tx({});
        byte_string_view enc{good};
        auto const result = decode_transaction(enc);
        ASSERT_FALSE(result.has_error());
        EXPECT_EQ(encode_transaction(result.value()), good);
    }

    struct Case
    {
        char const *name;
        Fields fields;
        DecodeError error;
    };

    Case const cases[] = {
        {"type 5", {.type = byte_string{0x05}}, DecodeError::InvalidTxnType},
        {"type 7", {.type = byte_string{0x07}}, DecodeError::InvalidTxnType},
        {"chain id above 64 bits",
         {.chain_id = encode_unsigned(uint256_t{1} << 64)},
         DecodeError::Overflow},
        {"nonce key above 256 bits",
         {.nonce_keys = encode_list2(encode_string2(byte_string(33, 0x01)))},
         DecodeError::Overflow},
        {"undefined frame mode",
         {.frames = encode_frame(4, 0, encode_gas_limits(1, 1))},
         DecodeError::Overflow},
        {"frame mode above 8 bits",
         {.frames = encode_frame(0x100, 0, encode_gas_limits(1, 1))},
         DecodeError::Overflow},
        {"reserved frame flag",
         {.frames = encode_frame(0, 8, encode_gas_limits(1, 1))},
         DecodeError::Overflow},
        {"frame flags above 8 bits",
         {.frames = encode_frame(0, 0x100, encode_gas_limits(1, 1))},
         DecodeError::Overflow},
        {"execution gas limit above 64 bits",
         {.frames =
              encode_frame(0, 0, encode_gas_limits(uint256_t{1} << 64, 1))},
         DecodeError::Overflow},
        {"state gas limit above 64 bits",
         {.frames =
              encode_frame(0, 0, encode_gas_limits(1, uint256_t{1} << 64))},
         DecodeError::Overflow},
        {"one gas limit",
         {.frames = encode_frame(0, 0, encode_list2(encode_unsigned(1u)))},
         DecodeError::InputTooShort},
        {"three gas limits",
         {.frames = encode_frame(
              0,
              0,
              encode_list2(
                  encode_unsigned(1u),
                  encode_unsigned(1u),
                  encode_unsigned(1u)))},
         DecodeError::InputTooLong},
        {"item after a frame's data",
         {.frames =
              encode_frame(0, 0, encode_gas_limits(1, 1), encode_unsigned(1u))},
         DecodeError::InputTooLong},
        {"undefined signature scheme",
         {.signatures = encode_signature(3, {})},
         DecodeError::Overflow},
        {"signature scheme above 8 bits",
         {.signatures = encode_signature(0x100, {})},
         DecodeError::Overflow},
        {"one-byte message",
         {.signatures = encode_signature(1, byte_string(1, 0x01))},
         DecodeError::InputTooShort},
        {"31-byte message",
         {.signatures = encode_signature(1, byte_string(31, 0x01))},
         DecodeError::InputTooShort},
        {"33-byte message",
         {.signatures = encode_signature(1, byte_string(33, 0x01))},
         DecodeError::InputTooLong},
        {"item after a signature",
         {.signatures = encode_signature(1, {}, encode_unsigned(1u))},
         DecodeError::InputTooLong},
        {"three fees",
         {.fees = encode_fees(encode_unsigned(1u))},
         DecodeError::InputTooLong},
        {"short blob versioned hash",
         {.blob_versioned_hashes =
              encode_list2(encode_string2(byte_string(31, 0x01)))},
         DecodeError::ArrayLengthUnexpected},
        {"item after the blob versioned hashes",
         {.trailing = encode_unsigned(1u)},
         DecodeError::InputTooLong},
    };

    for (auto const &[name, fields, error] : cases) {
        auto const bad = encode_frame_tx(fields);
        byte_string_view enc{bad};
        auto const result = decode_transaction(enc);
        ASSERT_TRUE(result.has_error()) << name;
        EXPECT_EQ(result.error(), error) << name;
    }

    // Bytes after the envelope.
    {
        auto const bad = encode_frame_tx({}) + byte_string{0xde, 0xad};
        byte_string_view enc{bad};
        auto const result = decode_transaction(enc);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.error(), DecodeError::InputTooLong);
    }
}
