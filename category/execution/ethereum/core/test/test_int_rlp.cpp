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
#include <category/core/runtime/uint128.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <span>

using namespace monad;
using namespace monad::rlp;

TEST(Rlp_Number, EncodeUnsignedSpan)
{
    auto const check = []<unsigned_integral T>(T const value) {
        auto const expected = encode_string2(to_big_compact<T>(value));
        byte_string buffer(expected.size() + 1, 0xaa);
        auto const remaining =
            encode_unsigned(std::span{buffer}.first(expected.size()), value);
        EXPECT_TRUE(remaining.empty());
        EXPECT_EQ(remaining.data(), buffer.data() + expected.size());
        EXPECT_EQ(buffer.substr(0, expected.size()), expected);
        EXPECT_EQ(buffer.back(), 0xaa);

        auto const tail = encode_unsigned(std::span{buffer}, value);
        EXPECT_EQ(tail.size(), 1);
        EXPECT_EQ(tail[0], 0xaa);
    };
    auto const check_type = [&]<typename T>() {
        for (unsigned const value : {0u, 1u, 127u, 128u, 255u}) {
            check(static_cast<T>(value));
        }
        for (unsigned byte = 1; byte < sizeof(T); ++byte) {
            unsigned char bytes[sizeof(T)]{};
            std::fill_n(bytes + sizeof(T) - byte, byte, 0xff);
            check(load_be<T>(bytes)); // just below the next byte width
            std::fill_n(bytes, sizeof(T), 0);
            bytes[sizeof(T) - byte - 1] = 1;
            check(load_be<T>(bytes));
            bytes[sizeof(T) - 1] = 1;
            check(load_be<T>(bytes));
        }
        unsigned char max_bytes[sizeof(T)];
        std::fill_n(max_bytes, sizeof(T), 0xff);
        check(load_be<T>(max_bytes));
    };
    check_type.template operator()<uint8_t>();
    check_type.template operator()<uint16_t>();
    check_type.template operator()<uint32_t>();
    check_type.template operator()<uint64_t>();
    check_type.template operator()<uint128_t>();
    check_type.template operator()<uint256_t>();
}

TEST(Rlp_Number, AppendUnsigned)
{
    auto const check = [](uint256_t const &value) {
        byte_string const prefix{0xaa, 0xbb};
        byte_string out = prefix;
        append_unsigned(out, value);
        EXPECT_EQ(
            out, prefix + encode_string2(to_big_compact<uint256_t>(value)));
    };
    for (unsigned const value : {0u, 1u, 127u, 128u, 255u, 256u}) {
        check(uint256_t{value});
    }
    for (unsigned byte = 1; byte <= sizeof(uint256_t); ++byte) {
        // Smallest values with `byte` significant bytes, and the largest.
        uint256_t const low = uint256_t{1} << (8 * (byte - 1));
        check(low);
        check(low | 1);
        check(low | 0x80);
        check(byte == sizeof(uint256_t) ? ~uint256_t{0} : (low << 8) - 1);
    }
    // Zero bytes inside and below the highest nonzero word.
    check(uint256_t{0x80} << 64);
    check((uint256_t{1} << 192) | 0x7f);
    check((uint256_t{0xff} << 128) | (uint256_t{1} << 64));
}

TEST(Rlp_Number, DecodeUnsigned)
{
    {
        auto const remaining = decode_length(monad::byte_string({}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 0);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x00}));
        EXPECT_TRUE(
            remaining.has_error() &&
            remaining.assume_error() == DecodeError::LeadingZero);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x0f}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 15);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x7a}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 122);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x04, 0x00}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 1024);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x03, 0x04}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 772);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x02, 0x29}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 553);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x04, 0x98}));
        EXPECT_TRUE(!remaining.has_error() && remaining.assume_value() == 1176);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x41, 0x42}));
        EXPECT_TRUE(
            !remaining.has_error() && remaining.assume_value() == 16706);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0x7b, 0x2a}));
        EXPECT_TRUE(
            !remaining.has_error() && remaining.assume_value() == 31530);
    }

    {
        auto const remaining = decode_length(monad::byte_string({0xff, 0xff}));
        EXPECT_TRUE(
            !remaining.has_error() && remaining.assume_value() == 65535);
    }
}

TEST(Rlp_Number, DecodeEncodeUnsigned)
{
    // integer 0
    {
        auto const encoding = encode_unsigned(0u);
        EXPECT_EQ(encoding, monad::byte_string({0x80}));

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint8_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(decoded_unsigned.value(), 0u);
    }

    // char 0
    {
        auto const encoding = encode_unsigned(uint8_t{0});
        EXPECT_EQ(encoding, monad::byte_string({0x80}));

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint8_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(decoded_unsigned.value(), uint8_t{0});
    }

    // integer 15
    {
        auto const encoding = encode_unsigned(15u);
        EXPECT_EQ(encoding, monad::byte_string({0x0f}));

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint8_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(decoded_unsigned.value(), 15u);
    }

    // char 15
    {
        auto const encoding = encode_unsigned(uint8_t{15});
        EXPECT_EQ(encoding, monad::byte_string({0x0f}));

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint8_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(decoded_unsigned.value(), uint8_t{15});
    }

    // integer 1024
    {
        auto const encoding = encode_unsigned(1024u);
        auto const ten_twenty_four_encoding =
            monad::byte_string({0x82, 0x04, 0x00});
        EXPECT_EQ(encoding, ten_twenty_four_encoding);

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint16_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(decoded_unsigned.value(), 1024u);
    }
}

TEST(Rlp_Number, DecodeEncodeBigNumers)
{

    // uint128_t
    {
        auto const encoding =
            encode_unsigned(0xbea34dd04b09ad3b6014251ee2457807_u128);
        auto const sorta_big_num = monad::byte_string(
            {0x90,
             0xbe,
             0xa3,
             0x4d,
             0xd0,
             0x4b,
             0x09,
             0xad,
             0x3b,
             0x60,
             0x14,
             0x25,
             0x1e,
             0xe2,
             0x45,
             0x78,
             0x07});
        EXPECT_EQ(encoding, sorta_big_num);

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint128_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(
            decoded_unsigned.value(), 0xbea34dd04b09ad3b6014251ee2457807_u128);
    }

    // uint256_t
    {
        auto const encoding = encode_unsigned(
            0xbea34dd04b09ad3b6014251ee24578074087ee60fda8c391cf466dfe5d687d7b_u256);
        auto const big_num = monad::byte_string(
            {0xa0, 0xbe, 0xa3, 0x4d, 0xd0, 0x4b, 0x09, 0xad, 0x3b, 0x60, 0x14,
             0x25, 0x1e, 0xe2, 0x45, 0x78, 0x07, 0x40, 0x87, 0xee, 0x60, 0xfd,
             0xa8, 0xc3, 0x91, 0xcf, 0x46, 0x6d, 0xfe, 0x5d, 0x68, 0x7d, 0x7b});
        EXPECT_EQ(encoding, big_num);

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned =
            decode_unsigned<uint256_t>(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(
            decoded_unsigned.value(),
            0xbea34dd04b09ad3b6014251ee24578074087ee60fda8c391cf466dfe5d687d7b_u256);
    }

    using namespace monad::literals;
    // bytes32
    {
        auto const encoding = encode_bytes32(
            0xbea34dd04b09ad3b6014251ee24578074087ee60fda8c391cf466dfe5d687d7b_bytes32);
        auto const big_be_num = monad::byte_string(
            {0xa0, 0xbe, 0xa3, 0x4d, 0xd0, 0x4b, 0x09, 0xad, 0x3b, 0x60, 0x14,
             0x25, 0x1e, 0xe2, 0x45, 0x78, 0x07, 0x40, 0x87, 0xee, 0x60, 0xfd,
             0xa8, 0xc3, 0x91, 0xcf, 0x46, 0x6d, 0xfe, 0x5d, 0x68, 0x7d, 0x7b});
        EXPECT_EQ(encoding, big_be_num);

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned = decode_bytes32(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(
            decoded_unsigned.value(),
            0xbea34dd04b09ad3b6014251ee24578074087ee60fda8c391cf466dfe5d687d7b_bytes32);
    }

    // address
    {
        auto const encoding =
            encode_address(0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address);
        auto const address = monad::byte_string(
            {0x94, 0xf8, 0x63, 0x63, 0x77, 0xb7, 0xa9, 0x98, 0xb5, 0x1a, 0x3c,
             0xf2, 0xbd, 0x71, 0x1b, 0x87, 0x0b, 0x3a, 0xb0, 0xad, 0x56});
        EXPECT_EQ(encoding, address);

        byte_string_view encoded_unsigned_view{encoding};
        auto const decoded_unsigned = decode_address(encoded_unsigned_view);
        ASSERT_FALSE(decoded_unsigned.has_error());
        EXPECT_EQ(encoded_unsigned_view.size(), 0);

        EXPECT_EQ(
            decoded_unsigned.value(),
            0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address);
    }
}

TEST(Rlp_Number, EncodeCombinations)
{
    // the integer list of 0 and 9
    auto const encoded_comb1 =
        encode_list2(encode_unsigned(0u), encode_unsigned(9u));
    EXPECT_EQ(encoded_comb1, monad::byte_string({0xC2, 0x80, 0x09}));

    // encoding list that is larger than 55 bytes
    auto const *const fifty_six_char_string =
        "Lorem ipsum dolor sit amet, consectetur adipisicing elit";
    auto const fifty_six_char_string_encoding = monad::byte_string(
        {0xb8, 0x38, 'L', 'o', 'r', 'e', 'm', ' ', 'i', 'p', 's', 'u',
         'm',  ' ',  'd', 'o', 'l', 'o', 'r', ' ', 's', 'i', 't', ' ',
         'a',  'm',  'e', 't', ',', ' ', 'c', 'o', 'n', 's', 'e', 'c',
         't',  'e',  't', 'u', 'r', ' ', 'a', 'd', 'i', 'p', 'i', 's',
         'i',  'c',  'i', 'n', 'g', ' ', 'e', 'l', 'i', 't'});
    auto const encoded_comb2 = encode_list2(
        encode_string2(to_byte_string_view(fifty_six_char_string)));
    auto const expected_list_encoding =
        monad::byte_string({0xf7 + 1, 58}) + fifty_six_char_string_encoding;
    EXPECT_EQ(encoded_comb2, expected_list_encoding);
}

TEST(Rlp_Number, DecodeUnsignedInto)
{
    // decode_unsigned_into accepts, decodes and consumes exactly what
    // decode_unsigned does: every prefix byte, with payloads short, long or
    // truncated, and with or without a leading zero.
    auto const check = []<unsigned_integral T>(T) {
        for (unsigned prefix = 0; prefix < 256; ++prefix) {
            for (size_t len = 0; len <= 40; ++len) {
                for (unsigned char const first :
                     std::initializer_list<unsigned char>{
                         0x00, 0x01, 0x7f, 0x80, 0xff}) {
                    byte_string enc(len + 1, 0xab);
                    enc[0] = static_cast<unsigned char>(prefix);
                    if (len > 0) {
                        enc[1] = first;
                    }
                    byte_string_view expected_rest{enc};
                    byte_string_view rest{enc};
                    auto const expected = decode_unsigned<T>(expected_rest);
                    T out{};
                    auto const result = decode_unsigned_into(rest, out);
                    ASSERT_EQ(result.has_error(), expected.has_error());
                    if (expected.has_error()) {
                        EXPECT_EQ(result.error(), expected.error());
                    }
                    else {
                        EXPECT_EQ(out, expected.value());
                        EXPECT_EQ(rest.size(), expected_rest.size());
                    }
                }
            }
        }
    };
    check(uint8_t{});
    check(uint64_t{});
    check(uint256_t{});
}
