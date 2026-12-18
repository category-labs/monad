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

#pragma once

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/execution/ethereum/core/transaction.hpp>

MONAD_NAMESPACE_BEGIN

// EIP-8141
struct FrameReceipt
{
    FrameStatus status{};
    uint64_t execution_gas_used{};
    uint64_t state_gas_used{};
    // The frame's logs are the next `log_count` logs of the receipt, after
    // those of the frames before it.
    uint64_t log_count{};

    friend bool
    operator==(FrameReceipt const &, FrameReceipt const &) = default;
};

static_assert(sizeof(FrameReceipt) == 32);
static_assert(alignof(FrameReceipt) == 8);

struct Receipt
{
    using Bloom = byte_string_fixed<256>;

    struct Log
    {
        byte_string data{};
        std::vector<bytes32_t> topics{};
        Address address{};

        friend bool operator==(Log const &, Log const &) = default;
    };

    Bloom bloom{}; // R_b
    uint64_t status{}; // R_z
    uint64_t gas_used{}; // R_u
    TransactionType type{}; // R_x
    std::vector<Log> logs{}; // R_l

    // EIP-8141. A type-6 receipt encodes these in place of `status` and
    // `bloom`.
    Address payer{};
    std::vector<FrameReceipt> frames{};

    void add_log(Receipt::Log const &);

    friend bool operator==(Receipt const &, Receipt const &) = default;
};

void populate_bloom(Receipt::Bloom &, Receipt::Log const &);

static_assert(sizeof(Receipt::Log) == 80);
static_assert(alignof(Receipt::Log) == 8);

static_assert(sizeof(Receipt) == 352);
static_assert(alignof(Receipt) == 8);

MONAD_NAMESPACE_END
