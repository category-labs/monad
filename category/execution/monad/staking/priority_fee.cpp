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

#include <category/core/int.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/monad/staking/config.hpp>
#include <category/execution/monad/staking/priority_fee.hpp>
#include <category/execution/monad/staking/util/constants.hpp>

MONAD_STAKING_NAMESPACE_BEGIN

void collect_priority_fee(State &state, uint256_t const &fee)
{
    state.add_to_balance(PRIORITY_FEE_DIST_ADDRESS, fee);
}

MONAD_STAKING_NAMESPACE_END
