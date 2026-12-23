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
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/core/rlp/config.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/core/rlp/encode.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/receipt_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <boost/outcome/try.hpp>

#include <bit>
#include <cstddef>
#include <cstdint>
#include <span>
#include <utility>
#include <vector>

MONAD_RLP_ANONYMOUS_NAMESPACE_BEGIN

static_assert(sizeof(Address) == 20);
static_assert(sizeof(bytes32_t) == 32);

// Addresses and topics are 20- and 32-byte strings: one header byte each.
constexpr size_t address_length = 1 + sizeof(Address);
constexpr size_t topic_length = 1 + sizeof(bytes32_t);

// encode_unsigned's output length for a 64-bit integer.
constexpr size_t unsigned_length(uint64_t const n)
{
    return n < 0x80 ? 1 : 1 + (static_cast<size_t>(std::bit_width(n)) + 7) / 8;
}

size_t log_payload_length(Receipt::Log const &log)
{
    return address_length + list_length(log.topics.size() * topic_length) +
           string_length(log.data);
}

std::span<unsigned char>
encode_log(std::span<unsigned char> d, Receipt::Log const &log)
{
    d = encode_list_prefix(d, log_payload_length(log));
    d = encode_string(d, to_byte_string_view(log.address.bytes));
    d = encode_list_prefix(d, log.topics.size() * topic_length);
    for (auto const &topic : log.topics) {
        d = encode_string(d, to_byte_string_view(topic.bytes));
    }
    return encode_string(d, log.data);
}

MONAD_RLP_ANONYMOUS_NAMESPACE_END

MONAD_RLP_NAMESPACE_BEGIN

// Encode

byte_string encode_log(Receipt::Log const &log)
{
    byte_string result;
    result.resize_and_overwrite(
        list_length(log_payload_length(log)),
        [&log](unsigned char *const buffer, size_t const size) {
            auto const rest = encode_log({buffer, size}, log);
            MONAD_ASSERT(rest.empty());
            return size;
        });
    return result;
}

byte_string encode_bloom(Receipt::Bloom const &bloom)
{
    return encode_string2(to_byte_string_view(bloom));
}

// Size every nested list up front, then encode the receipt with one
// allocation and no intermediate encodings.
byte_string encode_receipt(Receipt const &receipt)
{
    size_t logs_payload = 0;
    for (auto const &log : receipt.logs) {
        logs_payload += list_length(log_payload_length(log));
    }
    byte_string_view const bloom = to_byte_string_view(receipt.bloom);
    size_t const payload = unsigned_length(receipt.status) +
                           unsigned_length(receipt.gas_used) +
                           string_length(bloom) + list_length(logs_payload);

    bool const typed = receipt.type == TransactionType::eip1559 ||
                       receipt.type == TransactionType::eip2930 ||
                       receipt.type == TransactionType::eip4844 ||
                       receipt.type == TransactionType::eip7702;

    byte_string result;
    result.resize_and_overwrite(
        size_t{typed} + list_length(payload),
        [&](unsigned char *const buffer, size_t const size) {
            std::span<unsigned char> d{buffer, size};
            if (typed) {
                d[0] = static_cast<unsigned char>(receipt.type);
                d = d.subspan(1);
            }
            d = encode_list_prefix(d, payload);
            d = encode_unsigned(d, receipt.status);
            d = encode_unsigned(d, receipt.gas_used);
            d = encode_string(d, bloom);
            d = encode_list_prefix(d, logs_payload);
            for (auto const &log : receipt.logs) {
                d = encode_log(d, log);
            }
            MONAD_ASSERT(d.empty());
            return size;
        });
    return result;
}

// Decode
Result<Receipt::Bloom> decode_bloom(byte_string_view &enc)
{
    return decode_byte_string_fixed<256>(enc);
}

Result<std::vector<bytes32_t>> decode_topics(byte_string_view &enc)
{
    std::vector<bytes32_t> topics;
    BOOST_OUTCOME_TRY(auto payload, parse_list_metadata(enc));
    constexpr size_t topic_size =
        33; // 1 byte for header, 32 bytes for byte32_t
    auto const list_space = payload.size();
    topics.reserve(list_space / topic_size);

    while (payload.size() > 0) {
        BOOST_OUTCOME_TRY(auto const topic, decode_bytes32(payload));
        topics.emplace_back(topic);
    }

    if (MONAD_UNLIKELY(!payload.empty())) {
        return DecodeError::InputTooLong;
    }

    return topics;
}

Result<Receipt::Log> decode_log(byte_string_view &enc)
{
    Receipt::Log log;
    BOOST_OUTCOME_TRY(auto payload, parse_list_metadata(enc));
    BOOST_OUTCOME_TRY(log.address, decode_address(payload));
    BOOST_OUTCOME_TRY(log.topics, decode_topics(payload));
    BOOST_OUTCOME_TRY(log.data, decode_string(payload));

    if (MONAD_UNLIKELY(!payload.empty())) {
        return DecodeError::InputTooLong;
    }

    return log;
}

Result<std::vector<Receipt::Log>> decode_logs(byte_string_view &enc)
{
    std::vector<Receipt::Log> logs;
    BOOST_OUTCOME_TRY(auto payload, parse_list_metadata(enc));

    while (payload.size() > 0) {
        BOOST_OUTCOME_TRY(auto log, decode_log(payload));
        logs.emplace_back(std::move(log));
    }

    if (MONAD_UNLIKELY(!payload.empty())) {
        return DecodeError::InputTooLong;
    }

    return logs;
}

Result<Receipt> decode_untyped_receipt(byte_string_view &enc)
{
    Receipt receipt;
    BOOST_OUTCOME_TRY(auto payload, parse_list_metadata(enc));
    BOOST_OUTCOME_TRY(receipt.status, decode_unsigned<uint64_t>(payload));
    BOOST_OUTCOME_TRY(receipt.gas_used, decode_unsigned<uint64_t>(payload));
    BOOST_OUTCOME_TRY(receipt.bloom, decode_bloom(payload));
    BOOST_OUTCOME_TRY(receipt.logs, decode_logs(payload));

    if (MONAD_UNLIKELY(!payload.empty())) {
        return DecodeError::InputTooLong;
    }

    return receipt;
}

Result<Receipt> decode_receipt(byte_string_view &enc)
{
    if (MONAD_UNLIKELY(enc.empty())) {
        return DecodeError::InputTooShort;
    }

    Receipt receipt;

    unsigned char const first = enc[0];
    if (first < 0xc0) // eip 2718 - typed transaction envelope
    {
        enc = enc.substr(1);
        BOOST_OUTCOME_TRY(receipt, decode_untyped_receipt(enc));
        switch (first) {
        case 0x1:
            receipt.type = TransactionType::eip2930;
            break;
        case 0x2:
            receipt.type = TransactionType::eip1559;
            break;
        case 0x3:
            receipt.type = TransactionType::eip4844;
            break;
        case 0x4:
            receipt.type = TransactionType::eip7702;
            break;
        default:
            return DecodeError::InvalidTxnType;
        }

        return receipt;
    }
    else {
        BOOST_OUTCOME_TRY(receipt, decode_untyped_receipt(enc));
        receipt.type = TransactionType::legacy;

        return receipt;
    }
}

MONAD_RLP_NAMESPACE_END
