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
#include <category/core/result.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/traits.hpp>

#include <span>

// TODO unstable paths between versions
#if __has_include(<boost/outcome/experimental/status-code/status-code/config.hpp>)
    #include <boost/outcome/experimental/status-code/status-code/config.hpp>
    #include <boost/outcome/experimental/status-code/status-code/quick_status_code_from_enum.hpp>
#else
    #include <boost/outcome/experimental/status-code/config.hpp>
    #include <boost/outcome/experimental/status-code/quick_status_code_from_enum.hpp>
#endif

MONAD_NAMESPACE_BEGIN

struct Transaction;

enum class MonadBlockError
{
    Success = 0,
    TimestampMismatch,
    BaseFeeMismatch,
    SystemTransactionNotFirstInBlock,
    SystemTransactionOutOfOrder,
    DuplicateSystemTransaction,
    UnknownSystemTransaction,
    InvalidRewardValue,
    SlotNumberMismatch,
    MissingDistributionTransaction,
    DistributionTransactionNotLast,
    InvalidDistributionValue,
    MissingRewardTransaction,
};

template <class MonadConsensusBlockHeader>
Result<void>
static_validate_consensus_header(MonadConsensusBlockHeader const &);

template <Traits traits>
Result<void> static_validate_monad_body(
    std::span<Address const>, std::span<Transaction const>);

MONAD_NAMESPACE_END

BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE_BEGIN

template <>
struct quick_status_code_from_enum<monad::MonadBlockError>
    : quick_status_code_from_enum_defaults<monad::MonadBlockError>
{
    static constexpr auto const domain_name = "Monad Block Error";
    static constexpr auto const domain_uuid =
        "7d665b7a-094f-4eeb-b8f6-6cd7c3acb558";

    static std::initializer_list<mapping> const &value_mappings();
};

BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE_END
