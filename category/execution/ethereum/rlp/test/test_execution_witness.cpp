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
#include <category/execution/ethereum/rlp/encode2.hpp>
#include <category/execution/ethereum/rlp/execution_witness.hpp>

#include <ankerl/unordered_dense.h>

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <vector>

using namespace monad;

namespace
{
    byte_string make_minimal_witness()
    {
        return encode_execution_witness({}, {}, {}, {});
    }

    constexpr auto ADDR_X = 0x00000000000000000000000000000000deadbeef_address;
    constexpr auto ADDR_Y = 0x000000000000000000000000000000000baddcaf_address;
    constexpr auto ADDR_Z = 0xcafef00dcafef00dcafef00dcafef00dcafef00d_address;
}

TEST(ParseExecutionWitness, ValidMinimalWitness)
{
    auto const w = make_minimal_witness();
    auto const result = parse_execution_witness(w);
    ASSERT_FALSE(result.has_error());
    EXPECT_TRUE(result.value().block_rlp.empty());
    EXPECT_TRUE(result.value().encoded_nodes.empty());
    // Field [2] holds its filler and no code.
    auto const records = witness_code_records(result.value().encoded_codes);
    ASSERT_FALSE(records.has_error());
    EXPECT_TRUE(records.value().empty());
    EXPECT_TRUE(result.value().encoded_headers.empty());
    EXPECT_TRUE(result.value().encoded_parent_senders_and_authorities.empty());
    EXPECT_TRUE(
        result.value().encoded_grandparent_senders_and_authorities.empty());
}

TEST(ParseExecutionWitness, EmptyInput)
{
    auto const result = parse_execution_witness({});
    EXPECT_TRUE(result.has_error());
}

TEST(ParseExecutionWitness, OuterTypeNotList)
{
    // A single empty-string byte (0x80) is not a list.
    byte_string const bad{static_cast<unsigned char>(0x80)};
    auto const result = parse_execution_witness(bad);
    EXPECT_TRUE(result.has_error());
}

TEST(ParseExecutionWitness, Truncated)
{
    auto w = make_minimal_witness();
    w.resize(w.size() - 1);
    auto const result = parse_execution_witness(w);
    EXPECT_TRUE(result.has_error());
}

TEST(EncodeExecutionWitness, AllFieldsRoundtrip)
{
    // block_rlp is wrapped by the encoder as an RLP string; the parser hands
    // back the unwrapped payload.
    byte_string const block_rlp{0x01, 0x02, 0x03, 0x04};

    // The node blob is opaque to the encoder and emitted raw, so the parsed
    // [1] payload is exactly the input bytes.
    byte_string const nodes{0xaa, 0xbb, 0xcc, 0xdd, 0xee};

    // Codes are laid out for use in place; headers are wrapped as RLP
    // strings.
    std::vector<byte_string> const codes{
        byte_string{0x60, 0x00, 0x60, 0x00}, byte_string{0x00}};
    std::vector<byte_string> const headers{
        byte_string{0xde, 0xad}, byte_string{0xbe, 0xef, 0xfe}};

    ankerl::unordered_dense::segmented_set<Address> parents;
    parents.insert(ADDR_X);
    parents.insert(ADDR_Y);
    ankerl::unordered_dense::segmented_set<Address> grandparents;
    grandparents.insert(ADDR_Z);

    byte_string const encoded = encode_execution_witness(
        block_rlp, nodes, codes, headers, &parents, &grandparents);

    auto const result = parse_execution_witness(encoded);
    ASSERT_FALSE(result.has_error());
    auto const &w = result.value();

    EXPECT_EQ(w.block_rlp, byte_string_view{block_rlp});

    // [1] nodes: the blob emitted raw.
    EXPECT_EQ(w.encoded_nodes, byte_string_view{nodes});

    // [2] codes: each back in order, at an offset of the witness that is a
    // multiple of 8.
    auto records = witness_code_records(w.encoded_codes);
    ASSERT_FALSE(records.has_error());
    for (auto const &c : codes) {
        auto const code = next_witness_code(records.value());
        ASSERT_FALSE(code.has_error());
        EXPECT_EQ(code.value(), byte_string_view{c});
        EXPECT_EQ((code.value().data() - encoded.data()) % 8, 0);
    }
    EXPECT_TRUE(records.value().empty());

    // [3] headers: each entry wrapped as an RLP string.
    EXPECT_EQ(
        w.encoded_headers,
        byte_string_view{
            rlp::encode_string2(headers[0]) + rlp::encode_string2(headers[1])});

    // [4]/[5] addresses: emitted in sorted order, each wrapped as an RLP
    // string.
    std::vector<Address> sorted_parents{ADDR_X, ADDR_Y};
    std::sort(sorted_parents.begin(), sorted_parents.end());
    byte_string expected_parents;
    for (auto const &a : sorted_parents) {
        expected_parents += rlp::encode_string2(to_byte_string_view(a.bytes));
    }
    EXPECT_EQ(
        w.encoded_parent_senders_and_authorities,
        byte_string_view{expected_parents});
    EXPECT_EQ(
        w.encoded_grandparent_senders_and_authorities,
        byte_string_view{
            rlp::encode_string2(to_byte_string_view(ADDR_Z.bytes))});
}

TEST(EncodeExecutionWitness, CodesAlignedAtAnyPrefixLength)
{
    // Block RLP of every length modulo 8 moves field [2]; each code still
    // lands at a multiple of 8, followed by its zero padding.
    std::vector<byte_string> const codes{
        byte_string(1, 0x60), byte_string(31, 0x5b), byte_string(64, 0x01)};
    for (size_t n = 0; n < 64; ++n) {
        byte_string const block_rlp(n, 0x42);
        byte_string const encoded =
            encode_execution_witness(block_rlp, {}, codes, {});
        auto const w = parse_execution_witness(encoded);
        ASSERT_FALSE(w.has_error());
        auto records = witness_code_records(w.value().encoded_codes);
        ASSERT_FALSE(records.has_error());
        for (auto const &c : codes) {
            auto const code = next_witness_code(records.value());
            ASSERT_FALSE(code.has_error());
            EXPECT_EQ(code.value(), byte_string_view{c});
            EXPECT_EQ((code.value().data() - encoded.data()) % 8, 0);
            auto const *const end = code.value().data() + c.size();
            EXPECT_TRUE(std::all_of(
                end,
                end + WITNESS_CODE_ZERO_PADDING,
                [](unsigned char const b) { return b == 0; }));
        }
        EXPECT_TRUE(records.value().empty());
    }
}

TEST(EncodeExecutionWitness, CodesAlignedWhenBothListPrefixesGrow)
{
    // At fillers 7 and 14, a growing prefix skips offsets 200 and 208.
    byte_string const code(2, 0x60);
    byte_string const encoded = encode_execution_witness(
        byte_string(178, 0x42),
        {},
        std::vector<byte_string>{code},
        std::vector<byte_string>{byte_string(6, 0x42)});
    auto const w = parse_execution_witness(encoded);
    ASSERT_FALSE(w.has_error());
    EXPECT_EQ(w.value().encoded_codes[0], 21);
    auto records = witness_code_records(w.value().encoded_codes);
    ASSERT_FALSE(records.has_error());
    auto const decoded = next_witness_code(records.value());
    ASSERT_FALSE(decoded.has_error());
    EXPECT_EQ(decoded.value(), byte_string_view{code});
    EXPECT_EQ((decoded.value().data() - encoded.data()) % 8, 0);
}

TEST(EncodeExecutionWitness, CodePaddingMustBeZero)
{
    // A truncated PUSH32, which reads its immediate from the padding.
    std::vector<byte_string> const codes{byte_string{0x7f}};
    for (size_t const at : {size_t{1}, witness_code_padded_size(1) - 1}) {
        byte_string encoded = encode_execution_witness({}, {}, codes, {});
        auto const w = parse_execution_witness(encoded);
        ASSERT_FALSE(w.has_error());
        auto records = witness_code_records(w.value().encoded_codes);
        ASSERT_FALSE(records.has_error());
        auto const code =
            static_cast<size_t>(records.value().data() - encoded.data()) + 8;
        encoded[code + at] = 0x01;
        EXPECT_TRUE(next_witness_code(records.value()).has_error());
    }
}

TEST(EncodeExecutionWitness, TruncatedCodePaddingIsRejected)
{
    std::vector<byte_string> const codes{byte_string(16, 0x5b)};
    byte_string const encoded = encode_execution_witness({}, {}, codes, {});
    auto const w = parse_execution_witness(encoded);
    ASSERT_FALSE(w.has_error());
    auto records = witness_code_records(w.value().encoded_codes);
    ASSERT_FALSE(records.has_error());
    byte_string_view truncated =
        records.value().substr(0, records.value().size() - 1);
    EXPECT_TRUE(next_witness_code(truncated).has_error());
}
