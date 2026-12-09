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
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>

MONAD_NAMESPACE_BEGIN

struct BlockHeader;
struct BlobSchedule;
struct Transaction;

inline constexpr vm::TxContext EMPTY_TX_CONTEXT{
    .tx_gas_price{},
    .tx_origin{},
    .block_coinbase{},
    .block_number = 0,
    .block_timestamp = 0,
    .block_gas_limit = 0,
    .block_prev_randao{},
    .chain_id{},
    .block_base_fee{},
    .blob_base_fee{},
    .blob_hashes = nullptr,
    .blob_hashes_count = 0,
    .block_round = 0};

template <Traits traits>
vm::TxContext get_tx_context(
    Transaction const &, Address const &sender, BlockHeader const &,
    uint256_t const &chain_id, BlobSchedule const &blob_schedule);

// For a transaction whose gas price is not given by its own fields and the
// base fee alone.
vm::TxContext make_tx_context(
    Transaction const &, Address const &sender, uint256_t const &tx_gas_price,
    BlockHeader const &, uint256_t const &chain_id,
    BlobSchedule const &blob_schedule);

MONAD_NAMESPACE_END
