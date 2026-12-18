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

#pragma once

#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>

MONAD_NAMESPACE_BEGIN

// A block header together with the values execution derives from it, which
// are the same for every transaction in the block. Build one per block and
// hand it to the executors, so nothing below recomputes them per transaction.
//
// The header snapshot and derived fee cannot be modified independently.
// This is not a consensus object: only block_header is encoded or hashed.
struct ExecutionHeader
{
    BlockHeader const block_header;
    uint256_t const blob_base_fee;

    ExecutionHeader(
        BlockHeader const &header, BlobSchedule const &blob_schedule)
        : block_header{header}
        , blob_base_fee{get_base_fee_per_blob_gas(
              header.excess_blob_gas.value_or(0), blob_schedule)}
    {
    }

    // Existing consumers may read the consensus header, never mutate it.
    // NOLINTNEXTLINE(google-explicit-constructor)
    explicit(false) operator BlockHeader const &() const noexcept
    {
        return block_header;
    }

    ExecutionHeader(BlockHeader const &header, Chain const &chain)
        : ExecutionHeader{header, chain.get_blob_schedule(header.timestamp)}
    {
    }
};

MONAD_NAMESPACE_END
