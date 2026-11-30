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
#include <category/core/config.hpp>

#include <type_traits>
#include <variant>

struct monad_executor;

MONAD_NAMESPACE_BEGIN

namespace test
{
    struct SimulationTestAccess;
}

//
// Modalities
//

// The live execution modality always enforces strict validation.
struct LiveExecution
{
    constexpr explicit LiveExecution() = default;

    static constexpr bool strict_validation()
    {
        return true;
    }
};

// The simulation execution modality allows for relaxed validation, which can be
// configured by the user.
class Simulation
{
    // Only RPC is allowed to instantiate the execution client in simulation
    // mode. Tests construct it through `test::SimulationTestAccess`.
    friend struct ::monad_executor;
    friend struct test::SimulationTestAccess;

    bool strict_validation_;
    bytes32_t mode_seed_;

    constexpr explicit Simulation(
        bool const strict_validation, bytes32_t const &mode_seed)
        : strict_validation_{strict_validation}
        , mode_seed_{mode_seed}
    {
    }

public:
    constexpr bool strict_validation() const
    {
        return strict_validation_;
    }

    constexpr bytes32_t const &mode_seed() const
    {
        return mode_seed_;
    }
};

using ExecutionMode = std::variant<LiveExecution, Simulation>;

//
// Modality operations
//

// ALE seal and sealMessage use this seed to separate simulation ciphertexts
// from live execution and other requests. Live execution and replay use zero;
// RPC supplies a fresh seed per request and preserves it across retries.
constexpr bytes32_t mode_seed(ExecutionMode const &execution_mode)
{
    if (std::holds_alternative<Simulation>(execution_mode)) {
        return std::get<Simulation>(execution_mode).mode_seed();
    }
    return {};
}

// Determines whether to enforce strict or relaxed validation of transactions.
constexpr bool strict_validation(ExecutionMode const &execution_mode)
{
    return std::visit(
        [](auto const &mode) { return mode.strict_validation(); },
        execution_mode);
}

// Determines whether to check that the sender's state nonce equals the
// transaction nonce. Simulation assigns every transaction nonce itself, so a
// stale assignment would fail the check spuriously; like geth for a call
// without a nonce, simulation skips it in both validation modes.
constexpr bool sender_nonce_check(ExecutionMode const &execution_mode)
{
    return std::holds_alternative<LiveExecution>(execution_mode);
}

// Determines whether to check that the sender is an EOA (or a delegated EOA).
// Per the eth_simulateV1 spec, simulation skips this check in both validation
// modes.
constexpr bool sender_eoa_check(ExecutionMode const &execution_mode)
{
    return std::holds_alternative<LiveExecution>(execution_mode);
}

// Determines whether a simulated block without a base fee override inherits
// its parent's base fee. Like geth, eth_simulateV1 with `validation: true` uses
// a real base fee, so calls must cover it; with `validation: false` the base
// fee is 0. Monad's base fee is set by consensus, so the parent's base fee
// stands in for geth's computed one.
constexpr bool inherit_base_fee(ExecutionMode const &execution_mode)
{
    return strict_validation(execution_mode);
}

//
// Safety checks
//

// Ensure that the simulation modality cannot be default-constructed or directly
// constructed outside of the monad executor.
static_assert(!std::is_default_constructible_v<Simulation>);
static_assert(!std::is_constructible_v<Simulation, bool>);
static_assert(!std::is_constructible_v<Simulation, bool, bytes32_t const &>);
// Ensure that execution mode defaults to the live execution modality, and that
// strict validation is enforced. It would be catastrophic if live execution
// somehow ended up with strict validation disabled. This check and this comment
// are intentionally placed here to make it particularly easy for human and AI
// reviewers to immediately issue a P1 blocking change request if this code were
// to be changed or deleted.
static_assert(
    std::is_default_constructible_v<ExecutionMode> &&
    std::holds_alternative<LiveExecution>(ExecutionMode{}) &&
    strict_validation(ExecutionMode{}));
// Live execution must perform every sender check.
static_assert(
    sender_nonce_check(ExecutionMode{}) && sender_eoa_check(ExecutionMode{}));
static_assert(mode_seed(ExecutionMode{}) == bytes32_t{});

MONAD_NAMESPACE_END
