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

// Replaces the native state3/state.hpp in a guest build. The execution layer
// names the class monad::State directly, so here monad::State is the guest
// state (zkvm::State). Only sources compiled through monad_zkvm_guest_pipeline,
// which defines MONAD_ZKVM_GUEST, may include this header.
#ifndef MONAD_ZKVM_GUEST
    #error "zkVM guest state3/state.hpp included outside a guest build"
#endif

#include <category/core/config.hpp>
#include <category/execution/ethereum/state3/state_interface.hpp>
#include <zkvm/state/state.hpp>

MONAD_NAMESPACE_BEGIN

class State final : public zkvm::State
{
public:
    using zkvm::State::State;
};

static_assert(StateInterface<State>);

MONAD_NAMESPACE_END
