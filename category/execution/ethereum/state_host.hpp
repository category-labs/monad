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

#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/likely.h>
#include <category/core/throw.hpp>
#include <category/execution/domain/code_access.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/execute_message.hpp>
#include <category/execution/ethereum/native_transfer_log.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/reserve_balance.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/transaction_gas.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/delegation.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/page_storage_status.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/runtime/types.hpp>

#include <functional>
#include <utility>

MONAD_NAMESPACE_BEGIN

static_assert(sizeof(vm::Host) == 24);
static_assert(alignof(vm::Host) == 8);

class BlockHashBuffer;

class StateHostBase : public vm::Host
{
    BlockHashBuffer const &block_hash_buffer_;

protected:
    vm::TxContext const &tx_context_;
    State &state_;
    CallTracerBase &call_tracer_;

    size_t get_code_size_impl(Address const &) const;
    bytes32_t get_code_hash_impl(Address const &) const;
    size_t copy_code_impl(
        Address const &, size_t offset, uint8_t *data, size_t size) const;

public:
    bool const log_native_transfers_;
    trace::StateTracer &state_tracer_;

    StateHostBase(
        CallTracerBase &, trace::StateTracer &, vm::TxContext const &,
        BlockHashBuffer const &, State &, bool log_native_transfers) noexcept;

    virtual ~StateHostBase() noexcept = default;

    virtual bytes32_t
    get_storage(Address const &, bytes32_t const &key) const override;

    virtual StorageStatus set_storage(
        Address const &, bytes32_t const &key, bytes32_t const &value) override;

    virtual uint256_t get_balance(Address const &) const override;

    virtual size_t get_code_size(Address const &) const override;

    virtual bytes32_t get_code_hash(Address const &) const override;

    virtual size_t copy_code(
        Address const &, size_t offset, uint8_t *data,
        size_t size) const override;

    virtual std::optional<Address>
    resolve_delegation(Address const &) const override;

    virtual vm::TxContext const *get_tx_context() const noexcept override;

    virtual bytes32_t get_block_hash(int64_t) const override;

    virtual void emit_log(
        Address const &, uint8_t const *data, size_t data_size,
        bytes32_t const topics[], size_t num_topics) override;

    virtual bytes32_t
    get_transient_storage(Address const &, bytes32_t const &key) const override;

    virtual void set_transient_storage(
        Address const &, bytes32_t const &key, bytes32_t const &value) override;
};

static_assert(sizeof(StateHostBase) == 72);
static_assert(alignof(StateHostBase) == 8);

template <Traits traits>
struct StateHost final : public StateHostBase
{
    Transaction const &tx_;
    std::optional<uint256_t> base_fee_per_gas_;
    uint64_t i_;
    ChainContext<traits> const &chain_ctx_;
    // The depth of the access check of a private domain that is running, or
    // -1 outside one.
    int32_t domain_access_check_depth_{-1};
    // Whether an access check of a private domain has denied a call frame of
    // the transaction.
    bool domain_access_denied_{false};

    StateHost(
        CallTracerBase &call_tracer, trace::StateTracer &state_tracer,
        vm::TxContext const &tx_context,
        BlockHashBuffer const &block_hash_buffer, State &state,
        Transaction const &tx, std::optional<uint256_t> const base_fee_per_gas,
        uint64_t const i, ChainContext<traits> const &chain_ctx,
        bool const log_native_transfers = false) noexcept
        : StateHostBase{call_tracer, state_tracer, tx_context, block_hash_buffer, state, log_native_transfers}
        , tx_{tx}
        , base_fee_per_gas_{base_fee_per_gas}
        , i_{i}
        , chain_ctx_{chain_ctx}
    {
    }

    StateHost(
        CallTracerBase &, trace::StateTracer &, vm::TxContext const &,
        BlockHashBuffer const &, State &, Transaction const &,
        std::optional<uint256_t>, uint64_t, ChainContext<traits> const &&,
        bool = false) = delete;

    bool can_read_code_from_current_frame(Address const &address) const
    {
        if (MONAD_LIKELY(!is_private_domain(chain_ctx_))) {
            return true;
        }
        auto const *const spoke = domain_access_spoke(chain_ctx_);
        if (spoke == nullptr) {
            return true;
        }
        auto const *const ctx = runtime_context();
        if (ctx == nullptr) {
            return true;
        }
        return domain::can_read_code(
            state_, *spoke, ctx->env.recipient, address);
    }

    virtual size_t get_code_size(Address const &address) const override
    {
        MONAD_TRY
        {
            if (MONAD_UNLIKELY(!can_read_code_from_current_frame(address))) {
                return state_.get_code_size(address) > 0 ? 1 : 0;
            }
            return get_code_size_impl(address);
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual bytes32_t get_code_hash(Address const &address) const override
    {
        MONAD_TRY
        {
            if (MONAD_UNLIKELY(!can_read_code_from_current_frame(address))) {
                return bytes32_t{};
            }
            return get_code_hash_impl(address);
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual size_t copy_code(
        Address const &address, size_t const offset, uint8_t *const data,
        size_t const size) const override
    {
        MONAD_TRY
        {
            if (MONAD_UNLIKELY(!can_read_code_from_current_frame(address))) {
                return 0;
            }
            return copy_code_impl(address, offset, data, size);
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual bool account_exists(Address const &address) const override
    {
        static_assert(traits::evm_rev() >= EvmRevision::SpuriousDragon);

        MONAD_TRY
        {
            return !state_.account_is_dead(address);
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual bool
    selfdestruct(Address const &address, Address const &beneficiary) override
    {
        MONAD_TRY
        {
            auto const [result, transferred_balance] =
                state_.selfdestruct<traits>(address, beneficiary);

            call_tracer_.on_self_destruct(
                address, beneficiary, transferred_balance);

            emit_native_transfer_logs<traits>(
                state_,
                call_tracer_,
                address,
                beneficiary,
                transferred_balance,
                log_native_transfers_);

            return result;
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual vm::Result call(vm::Message const &msg) override
    {
        MONAD_TRY
        {
            vm::Result result;

            bool const denied = domain_access_denied_;
            if (msg.kind == vm::CallKind::Create ||
                msg.kind == vm::CallKind::Create2) {
                result =
                    ::monad::execute_create_message<traits>(this, state_, msg);

                // EIP-211
                if (result.status_code != CallStatus::Revert) {
                    result = vm::Result{
                        result.status_code,
                        result.gas_left,
                        result.gas_refund,
                        result.create_address};
                }
            }
            else {
                result =
                    ::monad::execute_call_message<traits>(this, state_, msg);
            }

            maybe_reset_domain_access_denied(denied, result.status_code);

            return result;
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    // Forgets the denials within a frame that halted exceptionally. The
    // compiler may halt a frame ahead of a call that the interpreter makes
    // first, and the two must agree on whether the transaction was denied. A
    // frame that returns or reverts makes the same calls under both.
    void maybe_reset_domain_access_denied(
        bool const previous, CallStatus const status) noexcept
    {
        if (status != CallStatus::Success && status != CallStatus::Revert) {
            domain_access_denied_ = previous;
        }
    }

    virtual AccessStatus access_account(Address const &address) override
    {
        MONAD_TRY
        {
            bool const precompile = is_private_domain(chain_ctx_)
                                        ? is_domain_precompile<traits>(address)
                                        : is_precompile<traits>(address);
            if (precompile) {
                return AccessStatus::Warm;
            }
            return state_.access_account(address);
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual AccessStatus
    access_storage(Address const &address, bytes32_t const &key) override
    {
        MONAD_TRY
        {
            return state_.access_storage<traits>(address, key);
        }
        MONAD_CATCH(...)
        {
            capture_current_exception();
        }
        stack_unwind();
    }

    virtual PageStorageStatus update_page(
        Address const &address, bytes32_t const &key,
        StorageStatus const status) override
    {
        if constexpr (traits::mip_8_active()) {
            MONAD_TRY
            {
                return state_.update_page<traits>(address, key, status);
            }
            MONAD_CATCH(...)
            {
                capture_current_exception();
            }
            stack_unwind();
        }
        else {
            MONAD_ABORT("update_page is MIP-8 only");
        }
    }

    CallTracerBase &get_call_tracer() noexcept
    {
        return call_tracer_;
    }
};

static_assert(sizeof(StateHost<EvmTraits<EvmRevision::LatestStable>>) == 144);
static_assert(alignof(StateHost<EvmTraits<EvmRevision::LatestStable>>) == 8);
static_assert(sizeof(StateHost<MonadTraits<MONAD_NEXT>>) == 144);
static_assert(alignof(StateHost<MonadTraits<MONAD_NEXT>>) == 8);

MONAD_NAMESPACE_END
