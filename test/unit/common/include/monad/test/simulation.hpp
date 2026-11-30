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

#include <category/core/bytes.hpp>
#include <category/execution/ethereum/execution_modalities.hpp>
#include <monad/test/config.hpp>

MONAD_TEST_NAMESPACE_BEGIN

struct SimulationTestAccess
{
    static constexpr Simulation make(
        bool const strict_validation, bytes32_t const &mode_seed = {},
        ChainKind const chain_kind = ChainKind::Public)
    {
        return Simulation{strict_validation, chain_kind, mode_seed};
    }
};

MONAD_TEST_NAMESPACE_END
