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

// Whose rules execution runs by: the public chain's or a private domain's.
enum class ChainKind : bool
{
    Public,
    PrivateDomain,
};

// The live execution modality always enforces strict validation.
class LiveExecution
{
    ChainKind chain_kind_{ChainKind::Public};

public:
    constexpr explicit LiveExecution() = default;

    constexpr explicit LiveExecution(ChainKind const chain_kind)
        : chain_kind_{chain_kind}
    {
    }

    static constexpr bool strict_validation()
    {
        return true;
    }

    constexpr bool private_domain() const
    {
        return chain_kind_ == ChainKind::PrivateDomain;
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
    ChainKind chain_kind_;
    bytes32_t mode_seed_;

    constexpr explicit Simulation(
        bool const strict_validation, ChainKind const chain_kind,
        bytes32_t const &mode_seed)
        : strict_validation_{strict_validation}
        , chain_kind_{chain_kind}
        , mode_seed_{mode_seed}
    {
    }

public:
    constexpr bool strict_validation() const
    {
        return strict_validation_;
    }

    constexpr bool private_domain() const
    {
        return chain_kind_ == ChainKind::PrivateDomain;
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

// Determines whether to check that the transaction's signature is well-formed
// (EIP-2). Simulation skips this check, as simulated transactions are unsigned.
constexpr bool sender_signature_check(ExecutionMode const &execution_mode)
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

// Determines whether to read every access-list entry of a block before
// executing its transactions. The reads happen before any transaction is
// validated, so they are only done when the transactions come from consensus
// or the canonical chain. Simulated transactions are user-supplied: prefetching
// them would let a request trigger as many database reads as fit in the
// request, even for transactions that validation then rejects.
constexpr bool access_list_prefetch(ExecutionMode const &execution_mode)
{
    return std::holds_alternative<LiveExecution>(execution_mode);
}

// Determines whether to skip validating the block header's EIP-7685 requests
// hash against the hash computed from the block's requests. The requests are
// processed either way; a simulated block has no given hash to validate, so
// simulation reports the computed one instead.
constexpr bool skip_requests_hash_validation(ExecutionMode const &mode)
{
    return std::holds_alternative<Simulation>(mode);
}

// Determines whether to execute by a private domain's rules rather than the
// public chain's: nothing is charged, there is no native token, and
// DOMAIN_SYSTEM_RELAYER delivers the L1's messages. Only Monad has private
// domains: see PROTOCOL.md in category-labs/monad-domains.
constexpr bool private_domain(ExecutionMode const &execution_mode)
{
    return std::visit(
        [](auto const &mode) { return mode.private_domain(); }, execution_mode);
}

//
// Safety checks
//

// Ensure that the simulation modality cannot be default-constructed or directly
// constructed outside of the monad executor.
static_assert(!std::is_default_constructible_v<Simulation>);
static_assert(!std::is_constructible_v<Simulation, bool, ChainKind>);
static_assert(
    !std::is_constructible_v<Simulation, bool, ChainKind, bytes32_t const &>);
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
    sender_nonce_check(ExecutionMode{}) && sender_eoa_check(ExecutionMode{}) &&
    sender_signature_check(ExecutionMode{}));
// Live execution must validate the requests hash in the block header (Ethereum
// only).
static_assert(!skip_requests_hash_validation(ExecutionMode{}));
// Execution mode defaults to the public chain's rules.
static_assert(!private_domain(ExecutionMode{}));
static_assert(mode_seed(ExecutionMode{}) == bytes32_t{});

MONAD_NAMESPACE_END
