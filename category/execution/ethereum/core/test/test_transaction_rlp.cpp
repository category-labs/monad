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
#include <category/core/int.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/transaction_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <utility>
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

TEST(Rlp_Transaction, SigningPayload)
{
    // signing_payload, built from the bytes a transaction was decoded from,
    // must match encode_transaction_for_signing of the decoded transaction.
    auto const check = [](byte_string const &tx) {
        byte_string_view enc{tx};
        auto const result = decode_transaction(enc);
        ASSERT_FALSE(result.has_error());
        ASSERT_TRUE(enc.empty());
        EXPECT_EQ(
            signing_payload(result.value(), tx),
            encode_transaction_for_signing(result.value()));
    };

    static constexpr auto to{
        0x3535353535353535353535353535353535353535_address};
    static constexpr auto r{
        0x28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276_u256};
    static constexpr auto s{
        0x67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83_u256};

    // Data sizes on both sides of the short and long list headers.
    std::vector<byte_string> datas;
    for (size_t const size :
         std::initializer_list<size_t>{0, 2, 20, 54, 56, 300, 70'000}) {
        datas.emplace_back(size, 0xab);
    }

    // Legacy v values, with and without EIP-155, and signature values on both
    // sides of one-byte encodings. r and s always differ in encoded length.
    for (auto const &v :
         {27_u256,
          28_u256,
          35_u256,
          36_u256,
          2709_u256,
          0x20000000000000024_u256,
          std::numeric_limits<uint256_t>::max() - 1,
          std::numeric_limits<uint256_t>::max()}) {
        for (auto const &[sig_r, sig_s] :
             std::initializer_list<std::pair<uint256_t, uint256_t>>{
                 {0, 0x80}, {0x7f, r}, {0x80, 0x7f}, {r, 0}}) {
            for (auto const &data : datas) {
                check(encode_list2(
                    encode_unsigned(0u), // nonce
                    encode_unsigned(1u), // gas_price
                    encode_unsigned(21'000u), // gas_limit
                    encode_address(to),
                    encode_unsigned(0u), // value
                    encode_string2(data),
                    encode_unsigned(v),
                    encode_unsigned(sig_r),
                    encode_unsigned(sig_s)));
            }
        }
    }

    AccessList const access_list{
        {0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address,
         {0xbea34dd04b09ad3b6014251ee24578074087ee60fda8c391cf466dfe5d687d7b_bytes32}}};
    Transaction const base{
        .sc = {.signature = {.r = r, .s = s, .y_parity = 1}, .chain_id = 1},
        .nonce = 9,
        .max_fee_per_gas = 20'000'000'000,
        .gas_limit = 21'000,
        .value = 0xde0b6b3a7640000_u256,
        .to = to};

    // Legacy contract creations, with and without EIP-155.
    for (auto const &data : datas) {
        Transaction t = base;
        t.to.reset();
        t.data = data;
        check(encode_transaction(t));
        t.sc.chain_id.reset();
        check(encode_transaction(t));
    }

    // Typed transactions, with a large chain ID, y_parity values beyond one
    // byte and, where the type allows it, contract creations.
    for (auto const type :
         {TransactionType::eip2930,
          TransactionType::eip1559,
          TransactionType::eip4844,
          TransactionType::eip7702}) {
        for (uint8_t const y_parity :
             std::initializer_list<uint8_t>{0, 1, 0x80}) {
            for (auto const &data : datas) {
                Transaction t = base;
                t.type = type;
                t.sc.signature.y_parity = y_parity;
                t.data = data;
                t.access_list = access_list;
                if (type != TransactionType::eip2930) {
                    t.max_priority_fee_per_gas = 1'000'000'000;
                }
                if (type == TransactionType::eip4844) {
                    t.max_fee_per_blob_gas = 1;
                    t.blob_versioned_hashes = {
                        0x01a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0_bytes32};
                }
                if (type == TransactionType::eip7702) {
                    t.authorization_list = {AuthorizationEntry{
                        .sc = {.signature = {.r = r, .s = s}, .chain_id = 1},
                        .address = to,
                        .nonce = 3}};
                }
                check(encode_transaction(t));
                t.sc.chain_id = std::numeric_limits<uint256_t>::max();
                check(encode_transaction(t));
                if (type == TransactionType::eip2930 ||
                    type == TransactionType::eip1559) {
                    t.to.reset();
                    check(encode_transaction(t));
                }
            }
        }
    }
}
