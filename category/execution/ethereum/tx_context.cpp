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
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/execution_header.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/evm/tx_context.hpp>

#include <cstdint>

MONAD_NAMESPACE_BEGIN

template <Traits traits>
vm::TxContext get_tx_context(
    Transaction const &tx, Address const &sender, ExecutionHeader const &hdr,
    uint256_t const &chain_id)
{
    return {
        .tx_gas_price = store_be_as<bytes32_t>(gas_price<traits>(
            tx, hdr.block_header.base_fee_per_gas.value_or(0))),
        .tx_origin = sender,
        .block_coinbase = hdr.block_header.beneficiary,
        .block_number = static_cast<int64_t>(hdr.block_header.number),
        .block_timestamp = static_cast<int64_t>(hdr.block_header.timestamp),
        .block_gas_limit = static_cast<int64_t>(hdr.block_header.gas_limit),
        .block_prev_randao =
            hdr.block_header.difficulty
                ? store_be_as<bytes32_t>(hdr.block_header.difficulty)
                : hdr.block_header.prev_randao,
        .chain_id = store_be_as<bytes32_t>(chain_id),
        .block_base_fee = store_be_as<bytes32_t>(
            hdr.block_header.base_fee_per_gas.value_or(0)),
        .blob_base_fee = store_be_as<bytes32_t>(hdr.blob_base_fee),
        .blob_hashes = tx.blob_versioned_hashes.data(),
        .blob_hashes_count = tx.blob_versioned_hashes.size(),
        .block_round = hdr.block_header.slot_number.value_or(0),
    };
}

EXPLICIT_TRAITS(get_tx_context);

MONAD_NAMESPACE_END
