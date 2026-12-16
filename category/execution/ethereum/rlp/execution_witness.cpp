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
#include <category/core/config.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/rlp/encode.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/execution_witness.hpp>

#include <ankerl/unordered_dense.h>

#include <boost/outcome/try.hpp>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>
#include <vector>

MONAD_NAMESPACE_BEGIN

Result<ExecutionWitness> parse_execution_witness(byte_string_view witness_bytes)
{
    byte_string_view view{witness_bytes.data(), witness_bytes.size()};

    // Strip the outer RLP list envelope.
    BOOST_OUTCOME_TRY(auto outer, rlp::parse_list_metadata(view));

    // No bytes may follow the outer list.
    if (MONAD_UNLIKELY(!view.empty())) {
        return rlp::DecodeError::InputTooLong;
    }

    ExecutionWitness w{};

    BOOST_OUTCOME_TRY(w.block_rlp, rlp::parse_string_metadata(outer));
    BOOST_OUTCOME_TRY(w.encoded_nodes, rlp::parse_list_metadata(outer));
    BOOST_OUTCOME_TRY(w.encoded_codes, rlp::parse_list_metadata(outer));
    BOOST_OUTCOME_TRY(w.encoded_headers, rlp::parse_list_metadata(outer));
    BOOST_OUTCOME_TRY(
        w.encoded_parent_senders_and_authorities,
        rlp::parse_list_metadata(outer));
    BOOST_OUTCOME_TRY(
        w.encoded_grandparent_senders_and_authorities,
        rlp::parse_list_metadata(outer));

    if (MONAD_UNLIKELY(!outer.empty())) {
        return rlp::DecodeError::InputTooLong;
    }

    return w;
}

Result<byte_string_view>
witness_code_records(byte_string_view const encoded_codes)
{
    if (encoded_codes.empty()) {
        return encoded_codes;
    }
    size_t const filler = 1 + size_t{encoded_codes[0]};
    if (MONAD_UNLIKELY(filler > encoded_codes.size())) {
        return rlp::DecodeError::InputTooShort;
    }
    return encoded_codes.substr(filler);
}

Result<byte_string_view> next_witness_code(byte_string_view &records)
{
    static_assert(std::endian::native == std::endian::little);
    if (MONAD_UNLIKELY(records.size() < sizeof(uint64_t))) {
        return rlp::DecodeError::InputTooShort;
    }
    uint64_t code_size;
    std::memcpy(&code_size, records.data(), sizeof(code_size));
    records.remove_prefix(sizeof(code_size));
    if (MONAD_UNLIKELY(code_size > records.size())) {
        return rlp::DecodeError::InputTooShort;
    }
    size_t const padded = witness_code_padded_size(code_size);
    if (MONAD_UNLIKELY(padded > records.size())) {
        return rlp::DecodeError::InputTooShort;
    }
    // Bytes up to the next multiple of 8, then whole words: padded is one.
    unsigned char nonzero = 0;
    size_t i = code_size;
    for (; (i & 7) != 0; ++i) {
        nonzero |= records[i];
    }
    uint64_t nonzero_words = 0;
    for (; i < padded; i += sizeof(uint64_t)) {
        uint64_t word;
        std::memcpy(&word, records.data() + i, sizeof(word));
        nonzero_words |= word;
    }
    if (MONAD_UNLIKELY((nonzero | nonzero_words) != 0)) {
        return rlp::DecodeError::NonCanonical;
    }
    byte_string_view const code = records.substr(0, code_size);
    records.remove_prefix(padded);
    return code;
}

byte_string encode_execution_witness(
    byte_string_view const block_rlp, byte_string_view const nodes,
    std::span<byte_string const> const codes,
    std::span<byte_string const> const headers,
    ankerl::unordered_dense::segmented_set<Address> const
        *const parent_senders_and_authorities,
    ankerl::unordered_dense::segmented_set<Address> const
        *const grandparent_senders_and_authorities)
{
    // 20-byte address → 1-byte length prefix (0x94) + 20 payload bytes.
    static_assert(sizeof(Address) == 20);
    constexpr size_t addr_string_size = 1 + sizeof(Address);

    // Pre-calc: payload size of every nested list, then total output size.
    size_t const nodes_payload = nodes.size();
    size_t codes_records = 0;
    for (auto const &c : codes) {
        codes_records += sizeof(uint64_t) + witness_code_padded_size(c.size());
    }
    size_t headers_payload = 0;
    for (auto const &h : headers) {
        headers_payload += rlp::string_length(h);
    }
    size_t const parent_payload =
        parent_senders_and_authorities
            ? parent_senders_and_authorities->size() * addr_string_size
            : 0;
    size_t const grandparent_payload =
        grandparent_senders_and_authorities
            ? grandparent_senders_and_authorities->size() * addr_string_size
            : 0;

    // The filler of field [2] puts its first code, hence every code, at an
    // offset that is a multiple of 8. Over 24 fillers, the prefixes of the
    // codes and of the outer list each grow at most once, which leaves at most
    // three runs of consecutive offsets: one of them covers every residue.
    size_t const before_codes =
        rlp::string_length(block_rlp) + rlp::list_length(nodes_payload);
    size_t const after_codes = rlp::list_length(headers_payload) +
                               rlp::list_length(parent_payload) +
                               rlp::list_length(grandparent_payload);
    auto const prefix_length = [](size_t const payload) {
        return rlp::list_length(payload) - payload;
    };
    size_t filler = 0;
    size_t codes_payload = 0;
    size_t outer_payload = 0;
    for (;; ++filler) {
        MONAD_ASSERT(filler < 24);
        codes_payload = 1 + filler + codes_records;
        outer_payload =
            before_codes + rlp::list_length(codes_payload) + after_codes;
        size_t const first_code = prefix_length(outer_payload) + before_codes +
                                  prefix_length(codes_payload) + 1 + filler +
                                  sizeof(uint64_t);
        if (first_code % 8 == 0) {
            break;
        }
    }

    byte_string result;
    result.resize_and_overwrite(
        rlp::list_length(outer_payload),
        [](auto *, size_t const count) { return count; });
    std::span<unsigned char> d{result};

    // Outer 6-field list
    d = rlp::encode_list_prefix(d, outer_payload);

    // [0] block_rlp wrapped as RLP string
    d = rlp::encode_string(d, block_rlp);

    // [1] nodes — the offset-format blob emitted raw inside a list envelope
    d = rlp::encode_list_prefix(d, nodes_payload);
    if (!nodes.empty()) {
        std::memcpy(d.data(), nodes.data(), nodes.size());
        d = d.subspan(nodes.size());
    }

    // [2] codes — filler, then length, bytes and zero padding of each
    d = rlp::encode_list_prefix(d, codes_payload);
    d[0] = static_cast<unsigned char>(filler);
    std::memset(d.data() + 1, 0, filler);
    d = d.subspan(1 + filler);
    for (auto const &c : codes) {
        uint64_t const code_size = c.size();
        std::memcpy(d.data(), &code_size, sizeof(code_size));
        d = d.subspan(sizeof(code_size));
        size_t const padded = witness_code_padded_size(c.size());
        std::memcpy(d.data(), c.data(), c.size());
        std::memset(d.data() + c.size(), 0, padded - c.size());
        d = d.subspan(padded);
    }

    // [3] headers — each pre-encoded header wrapped as RLP string
    d = rlp::encode_list_prefix(d, headers_payload);
    for (auto const &h : headers) {
        d = rlp::encode_string(d, h);
    }

    // segmented_set has no defined iteration order, so emit addresses in
    // sorted order to keep the encoding deterministic across runs.
    auto const encode_addresses =
        [](std::span<unsigned char> d,
           ankerl::unordered_dense::segmented_set<Address> const *const set) {
            if (!set) {
                return d;
            }
            std::vector<Address> sorted(set->begin(), set->end());
            std::sort(sorted.begin(), sorted.end());
            for (auto const &a : sorted) {
                d = rlp::encode_string(d, to_byte_string_view(a.bytes));
            }
            return d;
        };

    // [4] parent senders and authorities — list of address strings
    d = rlp::encode_list_prefix(d, parent_payload);
    d = encode_addresses(d, parent_senders_and_authorities);

    // [5] grandparent senders and authorities
    d = rlp::encode_list_prefix(d, grandparent_payload);
    d = encode_addresses(d, grandparent_senders_and_authorities);

    MONAD_ASSERT(d.empty());
    return result;
}

MONAD_NAMESPACE_END
