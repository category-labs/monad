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
#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/throw.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/block_hash_history.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/vm/evm/storage_status.hpp>
#include <category/vm/evm/tx_context.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>

MONAD_NAMESPACE_BEGIN

StateHostBase::StateHostBase(
    CallTracerBase &call_tracer, trace::StateTracer &state_tracer,
    vm::TxContext const &tx_context, BlockHashBuffer const &block_hash_buffer,
    State &state, bool const log_native_transfers) noexcept
    : block_hash_buffer_{block_hash_buffer}
    , tx_context_{tx_context}
    , state_{state}
    , call_tracer_{call_tracer}
    , log_native_transfers_{log_native_transfers}
    , state_tracer_{state_tracer}
{
}

bytes32_t
StateHostBase::get_storage(Address const &address, bytes32_t const &key) const
{
    MONAD_TRY
    {
        return state_.get_storage(address, key);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

StorageStatus StateHostBase::set_storage(
    Address const &address, bytes32_t const &key, bytes32_t const &value)
{
    MONAD_TRY
    {
        return state_.set_storage(address, key, value);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

uint256_t StateHostBase::get_balance(Address const &address) const
{
    MONAD_TRY
    {
        return state_.get_balance(address);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

size_t StateHostBase::get_code_size_impl(Address const &address) const
{
    if (MONAD_UNLIKELY(trace::is_code_tracer(state_tracer_))) {
        bytes32_t const hash = state_.get_code_hash(address);
        if (hash == NULL_HASH) {
            return 0;
        }
        auto const vcode = state_.read_code(hash);
        MONAD_ASSERT(vcode);
        trace::on_read_code(state_tracer_, hash, vcode->intercode());
        return vcode->intercode()->size();
    }
    return state_.get_code_size(address);
}

bytes32_t StateHostBase::get_code_hash_impl(Address const &address) const
{
    if (state_.account_is_dead(address)) {
        return bytes32_t{};
    }
    return state_.get_code_hash(address);
}

size_t StateHostBase::copy_code_impl(
    Address const &address, size_t const offset, uint8_t *const data,
    size_t const size) const
{
    if (MONAD_UNLIKELY(trace::is_code_tracer(state_tracer_))) {
        bytes32_t const hash = state_.get_code_hash(address);
        if (hash != NULL_HASH) {
            auto const vcode = state_.read_code(hash);
            MONAD_ASSERT(vcode);
            trace::on_read_code(state_tracer_, hash, vcode->intercode());
            return vcode->intercode()->copy_code(offset, data, size);
        }
        return 0;
    }
    return state_.copy_code(address, offset, data, size);
}

size_t StateHostBase::get_code_size(Address const &address) const
{
    MONAD_TRY
    {
        return get_code_size_impl(address);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

bytes32_t StateHostBase::get_code_hash(Address const &address) const
{
    MONAD_TRY
    {
        return get_code_hash_impl(address);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

size_t StateHostBase::copy_code(
    Address const &address, size_t const offset, uint8_t *const data,
    size_t const size) const
{
    MONAD_TRY
    {
        return copy_code_impl(address, offset, data, size);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

std::optional<Address>
StateHostBase::resolve_delegation(Address const &addr) const
{
    MONAD_TRY
    {
        // Consensus-internal EIP-7702 delegation resolution reads unmasked code
        // via copy_code_impl (not opcode-facing virtual copy_code), so private
        // code masking on EXTCODE* never interferes with delegation checks.
        uint8_t code_buffer[vm::evm::delegation_indicator_size + 1];
        size_t const actual_code_size = copy_code_impl(
            addr, 0, code_buffer, vm::evm::delegation_indicator_size + 1);

        std::span const code{code_buffer, actual_code_size};

        if (!vm::evm::is_delegated(code)) {
            return std::nullopt;
        }

        Address designation;
        std::ranges::copy(
            code.subspan(
                vm::evm::delegation_indicator_prefix_bytes.size(), sizeof(Address)),
            designation.bytes);
        return designation;
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

vm::TxContext const *StateHostBase::get_tx_context() const noexcept
{
    return &tx_context_;
}

// This attempts to read from the contract first before falling back to the
// block hash buffer. This is currently only called by the BLOCKHASH
// implementation which guarantees that the block_number is in range.
bytes32_t StateHostBase::get_block_hash(int64_t const block_number) const
{
    MONAD_TRY
    {
        MONAD_ASSERT(block_number >= 0);
        if (bytes32_t const block_hash = get_block_hash_history(
                state_, static_cast<uint64_t>(block_number));
            block_hash != bytes32_t{}) {
            return block_hash;
        }
        bytes32_t const block_hash =
            block_hash_buffer_.get(static_cast<uint64_t>(block_number));
        MONAD_ASSERT(block_hash != bytes32_t{});
        return block_hash;
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

void StateHostBase::emit_log(
    Address const &address, uint8_t const *const data, size_t const data_size,
    bytes32_t const topics[], size_t const num_topics)
{
    MONAD_TRY
    {
        Receipt::Log log{.data = {data, data_size}, .address = address};
        for (auto i = 0u; i < num_topics; ++i) {
            log.topics.emplace_back(topics[i]);
        }
        state_.store_log(log);
        call_tracer_.on_log(std::move(log));
        return;
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

bytes32_t StateHostBase::get_transient_storage(
    Address const &address, bytes32_t const &key) const
{
    MONAD_TRY
    {
        return state_.get_transient_storage(address, key);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

void StateHostBase::set_transient_storage(
    Address const &address, bytes32_t const &key, bytes32_t const &value)
{
    MONAD_TRY
    {
        return state_.set_transient_storage(address, key, value);
    }
    MONAD_CATCH(...)
    {
        capture_current_exception();
    }
    stack_unwind();
}

MONAD_NAMESPACE_END
