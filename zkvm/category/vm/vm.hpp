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

// Guest replacement for category/vm/vm.hpp: interpreter execution and
// message-memory allocation, without the host's JIT and threading dependencies.
//
// Varcode wrappers and their shared_ptr control blocks are cached by code hash;
// BlockState::code_ already caches decoded intercodes.

#pragma once

#include <category/core/bytes.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/interpreter/execute.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <category/vm/memory_pool.hpp>
#include <category/vm/runtime/allocator.hpp>
#include <category/vm/runtime/types.hpp>

#include <ankerl/unordered_dense.h>

#include <cstdint>
#include <memory>
#include <span>

namespace monad::vm
{
    class VM
    {
        runtime::EvmStackAllocator stack_allocator_;
        MemoryPool memory_pool_;
        // Share one wrapper per code hash for the VM's lifetime. Segmented
        // storage keeps references stable across insertions.
        ankerl::unordered_dense::segmented_map<bytes32_t, SharedVarcode>
            varcode_{};

    public:
        VM()
            : stack_allocator_{}
            , memory_pool_{8 * 1024 * 1024}
        {
            // Reserve initial capacity to avoid early rehashes when a block
            // accesses many distinct code hashes.
            varcode_.reserve(1024);
        }

        // Borrow the cached shared_ptr without changing its reference count.
        // The pointer stays valid until the VM is destroyed; null on a miss.
        SharedVarcode const *find_varcode(bytes32_t const &code_hash)
        {
            auto const it = varcode_.find(code_hash);
            if (it == varcode_.end()) {
                return nullptr;
            }
            return &it->second;
        }

        SharedVarcode const &try_insert_varcode(
            bytes32_t const &code_hash, SharedIntercode const &icode)
        {
            auto const [it, inserted] =
                varcode_.try_emplace(code_hash, nullptr);
            if (inserted) {
                it->second = std::make_shared<Varcode>(icode);
            }
            return it->second;
        }

        // Preload witness code under its verified hash, moving the intercode
        // without incrementing its reference count. Keep existing duplicates.
        void
        insert_varcode(bytes32_t const &code_hash, SharedIntercode &&intercode)
        {
            auto const [it, inserted] =
                varcode_.try_emplace(code_hash, nullptr);
            if (inserted) {
                it->second = std::make_shared<Varcode>(std::move(intercode));
            }
        }

        SharedVarcode const &try_insert_varcode_raw(
            bytes32_t const &code_hash, std::span<uint8_t const> const code)
        {
            auto const [it, inserted] =
                varcode_.try_emplace(code_hash, nullptr);
            if (inserted) {
                it->second =
                    std::make_shared<Varcode>(make_shared_intercode(code));
            }
            return it->second;
        }

        MemoryPool::Ref message_memory_ref()
        {
            return memory_pool_.alloc_ref();
        }

        uint32_t message_memory_capacity()
        {
            return memory_pool_.alloc_capacity();
        }

        template <Traits traits>
        Result execute(
            Host &host, Message const *const msg,
            bytes32_t const & /*code_hash*/, SharedVarcode const &vcode)
        {
            auto const &icode = vcode->intercode();
            auto rt_ctx = runtime::Context::from(host, msg, icode->code_span());

            auto *const prev_rt_ctx = host.set_runtime_context(&rt_ctx);
            auto const stack_ptr = stack_allocator_.allocate();
            interpreter::execute<traits>(rt_ctx, *icode, stack_ptr.get());
            auto result = rt_ctx.template copy_to_result<traits>();
            rt_ctx.template return_to<traits>(prev_rt_ctx);
            (void)host.set_runtime_context(prev_rt_ctx);
            host.rethrow_on_active_exception();
            return result;
        }

        template <Traits traits>
        Result execute_bytecode(
            Host &host, Message const *const msg,
            std::span<uint8_t const> const code)
        {
            auto rt_ctx = runtime::Context::from(host, msg, code);

            auto *const prev_rt_ctx = host.set_runtime_context(&rt_ctx);
            auto const stack_ptr = stack_allocator_.allocate();
            interpreter::execute<traits>(
                rt_ctx, interpreter::Intercode{code}, stack_ptr.get());
            auto result = rt_ctx.template copy_to_result<traits>();
            rt_ctx.template return_to<traits>(prev_rt_ctx);
            (void)host.set_runtime_context(prev_rt_ctx);
            host.rethrow_on_active_exception();
            return result;
        }
    };
}
