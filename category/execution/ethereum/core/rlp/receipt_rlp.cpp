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

#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/likely.h>
#include <category/core/result.hpp>
#include <category/core/rlp/config.hpp>
#include <category/core/rlp/decode_error.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/rlp/address_rlp.hpp>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/core/rlp/int_rlp.hpp>
#include <category/execution/ethereum/core/rlp/receipt_rlp.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/rlp/decode.hpp>
#include <category/execution/ethereum/rlp/encode2.hpp>

#include <boost/outcome/try.hpp>

#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

MONAD_RLP_NAMESPACE_BEGIN

// Encode
byte_string encode_topics(std::vector<bytes32_t> const &topics)
{
    byte_string result{};
    for (auto const &i : topics) {
        result += encode_bytes32(i);
    }
    return encode_list2(result);
}

byte_string encode_log(Receipt::Log const &log)
{
    return encode_list2(
        encode_address(log.address),
        encode_topics(log.topics),
        encode_string2(log.data));
}

byte_string encode_bloom(Receipt::Bloom const &bloom)
{
    return encode_string2(to_byte_string_view(bloom));
}

byte_string encode_eip8141_receipt(Receipt const &receipt)
{
    byte_string frames;
    size_t log_index = 0;
    for (auto const &frame : receipt.frames) {
        MONAD_ASSERT(frame.log_count <= receipt.logs.size() - log_index);
        byte_string logs;
        for (uint64_t i = 0; i < frame.log_count; ++i) {
            logs += encode_log(receipt.logs[log_index++]);
        }
        frames += encode_list2(
            encode_unsigned(std::to_underlying(frame.status)),
            encode_list2(
                encode_unsigned(frame.execution_gas_used),
                encode_unsigned(frame.state_gas_used)),
            encode_list2(logs));
    }
    MONAD_ASSERT(log_index == receipt.logs.size());

    auto receipt_bytes = encode_list2(
        encode_unsigned(receipt.gas_used),
        encode_address(receipt.payer),
        encode_list2(frames));
    receipt_bytes.insert(
        receipt_bytes.begin(), static_cast<unsigned char>(receipt.type));
    return receipt_bytes;
}

byte_string encode_receipt(Receipt const &receipt)
{
    if (receipt.type == TransactionType::eip8141) {
        return encode_eip8141_receipt(receipt);
    }

    byte_string log_result{};

    for (auto const &i : receipt.logs) {
        log_result += encode_log(i);
    }

    auto receipt_bytes = encode_list2(
        encode_unsigned(receipt.status),
        encode_unsigned(receipt.gas_used),
        encode_bloom(receipt.bloom),
        encode_list2(log_result));

    if (receipt.type == TransactionType::eip1559 ||
        receipt.type == TransactionType::eip2930 ||
        receipt.type == TransactionType::eip4844 ||
        receipt.type == TransactionType::eip7702) {
        receipt_bytes.insert(
            receipt_bytes.begin(), static_cast<unsigned char>(receipt.type));
    }
    return receipt_bytes;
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

Result<Receipt> decode_eip8141_receipt(byte_string_view &enc)
{
    Receipt receipt;
    BOOST_OUTCOME_TRY(auto payload, parse_list_metadata(enc));

    receipt.type = TransactionType::eip8141;
    BOOST_OUTCOME_TRY(receipt.gas_used, decode_unsigned<uint64_t>(payload));
    BOOST_OUTCOME_TRY(receipt.payer, decode_address(payload));

    BOOST_OUTCOME_TRY(auto frames_payload, parse_list_metadata(payload));
    while (!frames_payload.empty()) {
        FrameReceipt frame;
        BOOST_OUTCOME_TRY(
            auto frame_payload, parse_list_metadata(frames_payload));

        BOOST_OUTCOME_TRY(
            auto const status, decode_unsigned<uint8_t>(frame_payload));
        if (MONAD_UNLIKELY(status > std::to_underlying(FrameStatus::Skipped))) {
            return DecodeError::Overflow;
        }
        frame.status = static_cast<FrameStatus>(status);

        BOOST_OUTCOME_TRY(auto gas_used, parse_list_metadata(frame_payload));
        BOOST_OUTCOME_TRY(
            frame.execution_gas_used, decode_unsigned<uint64_t>(gas_used));
        BOOST_OUTCOME_TRY(
            frame.state_gas_used, decode_unsigned<uint64_t>(gas_used));
        if (MONAD_UNLIKELY(!gas_used.empty())) {
            return DecodeError::InputTooLong;
        }

        BOOST_OUTCOME_TRY(auto const logs, decode_logs(frame_payload));
        frame.log_count = logs.size();
        for (auto const &log : logs) {
            receipt.add_log(log);
        }

        if (MONAD_UNLIKELY(!frame_payload.empty())) {
            return DecodeError::InputTooLong;
        }

        receipt.frames.emplace_back(frame);
    }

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
        if (first == 0x6) {
            return decode_eip8141_receipt(enc);
        }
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
