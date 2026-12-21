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
#include <category/core/fiber/config.hpp>
#include <category/execution/ethereum/core/transaction.hpp>

#include <cstddef>
#include <span>

MONAD_FIBER_NAMESPACE_BEGIN
class FiberGroup;
MONAD_FIBER_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

class BlockState;

struct AccessListPrefetchConfig
{
    // The calling thread reads one part and fibers read the others.
    size_t max_parts{4};
    // Reads (accounts plus slots) that justify another part.
    size_t min_reads_per_part{256};
};

struct AccessListPrefetchCounts
{
    size_t accounts;
    size_t keys;
};

// Reads every account and slot the transactions' access lists name into
// `block_state`, ahead of the transactions.
AccessListPrefetchCounts prefetch_access_lists(
    std::span<Transaction const>, BlockState &, fiber::FiberGroup &,
    AccessListPrefetchConfig const & = {});

MONAD_NAMESPACE_END
