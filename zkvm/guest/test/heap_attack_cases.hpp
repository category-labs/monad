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

// Block-scale heap attacks for the guest self-test. Each case runs EVM
// bytecode through the guest's VM in successive messages, as a block's
// transactions would. Precompile calls go through the guest's dispatch;
// every other call runs the case's callee. Without output and memory buffer
// reuse, each call or transaction allocates again and the guest never frees:
// every case requests more than the guest heap, about 407 MiB of its 512 MiB
// of RAM. With reuse, the first message may grow the heap by a few buffers
// and later messages must leave it where it was. A case stops at the first
// violation, so a guest without reuse fails the case instead of exhausting
// its heap.

#pragma once

#include <category/core/bytes.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/host.hpp>
#include <category/vm/vm.hpp>
#include <zkvm/core/zisk_alloc.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace monad::vm::test::heap_attacks
{
    using namespace compiler;

    using Bytecode = std::vector<uint8_t>;
    using AttackTraits = EvmTraits<EvmRevision::Osaka>;

    // Each code under its own hash, as in a block: a VM that keeps one
    // Varcode per hash would otherwise hand every code of a case the first's.
    inline SharedVarcode
    insert_code(VM &vm, std::span<uint8_t const> const code)
    {
        auto const hash =
            to_bytes(keccak256(byte_string_view{code.data(), code.size()}));
        return vm.try_insert_varcode_raw(hash, code);
    }

    // EIP-7825's transaction gas cap; 60 M gas is a full block. A transaction
    // pays 21,000 gas before its code runs (these carry no calldata).
    constexpr uint64_t message_gas_cap = uint64_t{1} << 24;
    constexpr uint64_t block_gas = 60'000'000;
    constexpr uint64_t intrinsic_gas = 21'000;
    constexpr uint16_t callee_address = 0x1234;
    // More output than the guest heap could hold without reuse.
    constexpr uint64_t min_requested_output = uint64_t{448} << 20;

    // Bytecode with forward jumps: ref() writes a PUSH2 that finish() aims
    // at the JUMPDEST of the matching label().
    class Program
    {
        Bytecode code_;
        std::vector<size_t> labels_;
        std::vector<std::pair<size_t, size_t>> refs_;

    public:
        void ops(std::initializer_list<uint8_t> const ops)
        {
            code_.insert(code_.end(), ops);
        }

        void push(uint64_t value)
        {
            if (value == 0) {
                code_.push_back(PUSH0);
                return;
            }
            uint8_t bytes = 0;
            for (uint64_t v = value; v != 0; v >>= 8) {
                ++bytes;
            }
            code_.push_back(static_cast<uint8_t>(PUSH0 + bytes));
            for (uint8_t i = bytes; i-- > 0;) {
                code_.push_back(static_cast<uint8_t>(value >> (8 * i)));
            }
        }

        size_t new_label()
        {
            labels_.push_back(0);
            return labels_.size() - 1;
        }

        void label(size_t const id)
        {
            labels_[id] = code_.size();
            code_.push_back(JUMPDEST);
        }

        void ref(size_t const id)
        {
            refs_.emplace_back(code_.size() + 1, id);
            code_.insert(code_.end(), {PUSH2, 0, 0});
        }

        Bytecode finish()
        {
            for (auto const &[at, id] : refs_) {
                code_[at] = static_cast<uint8_t>(labels_[id] >> 8);
                code_[at + 1] = static_cast<uint8_t>(labels_[id]);
            }
            return std::move(code_);
        }
    };

    // Precompiles run through the guest's dispatch, which owns their output
    // buffers as in block execution. Any other address runs the callee. State
    // callbacks answer as for empty, warm accounts.
    struct AttackHost final : Host
    {
        VM &vm;
        SharedVarcode callee;
        unsigned calls = 0;
        TxContext tx_context{};

        AttackHost(VM &engine, std::span<uint8_t const> const callee_code)
            : vm{engine}
            , callee{insert_code(engine, callee_code)}
        {
        }

        bool account_exists(Address const &) const override
        {
            return false;
        }

        bytes32_t get_storage(Address const &, bytes32_t const &) const override
        {
            return {};
        }

        StorageStatus set_storage(
            Address const &, bytes32_t const &, bytes32_t const &) override
        {
            return StorageStatus::Assigned;
        }

        uint256_t get_balance(Address const &) const override
        {
            return 0;
        }

        size_t get_code_size(Address const &) const override
        {
            return 0;
        }

        bytes32_t get_code_hash(Address const &) const override
        {
            return {};
        }

        size_t
        copy_code(Address const &, size_t, uint8_t *, size_t) const override
        {
            return 0;
        }

        bool selfdestruct(Address const &, Address const &) override
        {
            return false;
        }

        Result call(Message const &message) override
        {
            ++calls;
            if (auto result =
                    check_call_eth_precompile<AttackTraits>(message)) {
                return std::move(*result);
            }
            return vm.execute<AttackTraits>(
                *this, &message, bytes32_t{}, callee);
        }

        TxContext const *get_tx_context() const override
        {
            return &tx_context;
        }

        bytes32_t get_block_hash(int64_t) const override
        {
            return {};
        }

        void emit_log(
            Address const &, uint8_t const *, size_t, bytes32_t const[],
            size_t) override
        {
        }

        AccessStatus access_account(Address const &) override
        {
            return AccessStatus::Warm;
        }

        AccessStatus access_storage(Address const &, bytes32_t const &) override
        {
            return AccessStatus::Warm;
        }

        bytes32_t
        get_transient_storage(Address const &, bytes32_t const &) const override
        {
            return {};
        }

        void set_transient_storage(
            Address const &, bytes32_t const &, bytes32_t const &) override
        {
        }

        PageStorageStatus
        update_page(Address const &, bytes32_t const &, StorageStatus) override
        {
            return {};
        }
    };

    // Runs transactions of one block, with gas limits of message_gas that sum
    // to total_gas (the last takes what is left); transaction i runs
    // mains[i], or the last of mains once they run out. Each limit must be at
    // most EIP-7825's cap and at most the gas the block has left after the
    // gas the earlier transactions used (refunds ignored), so the block holds
    // every transaction; its code gets the limit minus the intrinsic gas.
    // Each must end with `expected`. The first message may grow the heap by
    // at most warm_up_growth bytes, counted once the VM's pooled message
    // memory exists; later messages must not move it.
    inline bool run_messages(
        VM &vm, AttackHost &host, std::span<SharedVarcode const> const mains,
        uint64_t const total_gas, uint64_t const message_gas,
        size_t const warm_up_growth, CallStatus const expected)
    {
        size_t start = 0;
        size_t warm = 0;
        size_t index = 0;
        uint64_t block_used = 0;
        for (uint64_t remaining = total_gas; remaining > 0; ++index) {
            uint64_t const gas =
                remaining < message_gas ? remaining : message_gas;
            if (gas > message_gas_cap || gas > block_gas - block_used ||
                gas <= intrinsic_gas) {
                return false;
            }
            auto memory = vm.message_memory_ref();
            if (index == 0) {
                start = ZISK_BUMP_HEAP_POS;
            }
            Message message{};
            message.kind = CallKind::Call;
            message.gas = static_cast<int64_t>(gas - intrinsic_gas);
            message.memory_handle = memory.get();
            message.memory = memory.get();
            message.memory_capacity = vm.message_memory_capacity();
            auto const &main = mains[std::min(index, mains.size() - 1)];
            auto const result =
                vm.execute<AttackTraits>(host, &message, bytes32_t{}, main);
            if (result.status_code != expected) {
                return false;
            }
            remaining -= gas;
            block_used += gas - static_cast<uint64_t>(result.gas_left);
            if (index == 0) {
                warm = ZISK_BUMP_HEAP_POS;
                if (warm - start > warm_up_growth) {
                    return false;
                }
            }
            else if (ZISK_BUMP_HEAP_POS != warm) {
                return false;
            }
        }
        return true;
    }

    inline bool run_messages(
        VM &vm, AttackHost &host, std::span<uint8_t const> const code,
        uint64_t const total_gas, uint64_t const message_gas,
        size_t const warm_up_growth, CallStatus const expected)
    {
        SharedVarcode const main = insert_code(vm, code);
        return run_messages(
            vm,
            host,
            {&main, 1},
            total_gas,
            message_gas,
            warm_up_growth,
            expected);
    }

    // JUMPDEST, 16 copies of `call` and a jump back to the start: the loop
    // runs until the message is out of gas.
    inline Bytecode call_loop(std::initializer_list<uint8_t> const call)
    {
        Bytecode code{JUMPDEST};
        for (unsigned i = 0; i < 16; ++i) {
            code.insert(code.end(), call);
        }
        code.insert(code.end(), {PUSH0, JUMP});
        return code;
    }

    // IDENTITY echoes 128 KiB of the caller's memory per call, about 12,400
    // gas each: some 4,800 outputs in a block.
    constexpr uint32_t identity_input_size = 128 * 1024;

    inline Bytecode identity_code()
    {
        // STATICCALL(GAS, 0x04, 0, identity_input_size, 0, 0); POP
        return call_loop(
            {PUSH0,
             PUSH0,
             PUSH3,
             static_cast<uint8_t>(identity_input_size >> 16),
             static_cast<uint8_t>(identity_input_size >> 8),
             static_cast<uint8_t>(identity_input_size),
             PUSH0,
             PUSH1,
             4,
             GAS,
             STATICCALL,
             POP});
    }

    inline bool check_block_identity_calls(VM &vm)
    {
        AttackHost host{vm, {}};
        return run_messages(
                   vm,
                   host,
                   identity_code(),
                   block_gas,
                   message_gas_cap,
                   size_t{1} << 20,
                   CallStatus::OutOfGas) &&
               uint64_t{host.calls} * identity_input_size >=
                   min_requested_output;
    }

    // The callee returns 8 KiB of its memory, about 1,000 gas a call: some
    // 59,000 outputs in a block.
    constexpr uint16_t return_output_size = 8 * 1024;

    inline Bytecode return_code()
    {
        // STATICCALL(GAS, callee_address, 0, 0, 0, 0); POP
        return call_loop(
            {PUSH0,
             PUSH0,
             PUSH0,
             PUSH0,
             PUSH2,
             static_cast<uint8_t>(callee_address >> 8),
             static_cast<uint8_t>(callee_address),
             GAS,
             STATICCALL,
             POP});
    }

    inline Bytecode return_callee()
    {
        return {
            PUSH2,
            static_cast<uint8_t>(return_output_size >> 8),
            static_cast<uint8_t>(return_output_size),
            PUSH0,
            RETURN};
    }

    inline bool check_block_return_calls(VM &vm)
    {
        auto const callee = return_callee();
        AttackHost host{vm, callee};
        return run_messages(
                   vm,
                   host,
                   return_code(),
                   block_gas,
                   message_gas_cap,
                   size_t{1} << 20,
                   CallStatus::OutOfGas) &&
               uint64_t{host.calls} * return_output_size >=
                   min_requested_output;
    }

    // A transaction's frames share the VM's 8 MiB message buffer; a child's
    // memory starts after its parent's. The callee reads five words of
    // calldata (mode, depth, size, bottom, leaves):
    //   mode != 0, depth > 0: copy the words to the end of `size` bytes of
    //     memory with depth - 1 (and size - shrink, for a callee built with a
    //     shrink), and call the callee with them;
    //   mode != 0, depth == 0: grow memory to `bottom` bytes, the last word
    //     zero, and call the callee `leaves` times with that word;
    //   mode == 0: MSTORE(0, 1).
    // 127 frames of 64 KiB and a bottom of 65,376 bytes fill the buffer
    // exactly, so the leaf's MSTORE must grow memory: the runtime then
    // allocates twice the transaction's total, about 16 MiB. Reuse keeps that
    // buffer for the next transaction's growth.
    constexpr uint64_t memory_depth = 127;
    constexpr uint64_t memory_frame_size = 64 * 1024;
    constexpr uint64_t memory_main_size = 160;
    constexpr uint64_t memory_bottom =
        8 * 1024 * 1024 - memory_main_size - memory_depth * memory_frame_size;

    inline Bytecode memory_callee(uint64_t const shrink = 0)
    {
        Program p;
        auto const node = p.new_label();
        auto const descend = p.new_label();
        auto const loop = p.new_label();
        auto const done = p.new_label();
        auto const call = [&](uint8_t const args_offset_dup, uint64_t args) {
            // CALL(GAS, callee, 0, <args offset>, args, 0, 0); POP
            p.push(0);
            p.push(0);
            p.push(args);
            p.ops({args_offset_dup});
            p.push(0);
            p.push(callee_address);
            p.ops({GAS, CALL, POP});
        };
        p.push(0);
        p.ops({CALLDATALOAD});
        p.ref(node);
        p.ops({JUMPI});
        // Leaf.
        p.push(1);
        p.push(0);
        p.ops({MSTORE, STOP});
        p.label(node);
        p.push(32);
        p.ops({CALLDATALOAD, DUP1});
        p.ref(descend);
        p.ops({JUMPI});
        // Bottom: [0] -> [bottom - 32], with that word zeroed.
        p.ops({POP});
        p.push(96);
        p.ops({CALLDATALOAD});
        p.push(32);
        p.ops({SWAP1, SUB});
        p.push(0);
        p.ops({DUP2, MSTORE});
        p.push(128);
        p.ops({CALLDATALOAD}); // [leaves, bottom - 32]
        p.label(loop);
        p.ops({DUP1, ISZERO});
        p.ref(done);
        p.ops({JUMPI});
        call(DUP5, 32);
        p.push(1);
        p.ops({SWAP1, SUB});
        p.ref(loop);
        p.ops({JUMP});
        p.label(done);
        p.ops({STOP});
        // Node: [depth] -> copy the words to size - 160, depth - 1 at
        // size - 128, and call with them.
        p.label(descend);
        p.push(64);
        p.ops({CALLDATALOAD});
        p.push(160);
        p.ops({SWAP1, SUB});
        p.push(160);
        p.push(0);
        p.ops({DUP3, CALLDATACOPY, DUP2});
        p.push(1);
        p.ops({SWAP1, SUB, DUP2});
        p.push(32);
        p.ops({ADD, MSTORE});
        if (shrink != 0) {
            // size - shrink at size - 96
            p.push(64);
            p.ops({CALLDATALOAD});
            p.push(shrink);
            p.ops({SWAP1, SUB, DUP2});
            p.push(64);
            p.ops({ADD, MSTORE});
        }
        call(DUP4, 160);
        p.ops({STOP});
        return p.finish();
    }

    // Main writes the five words (1, depth, frame size, bottom, one leaf;
    // by default 127 frames of 64 KiB) and calls the callee with them. With
    // main_words above five, main first extends its own memory to that many
    // words: the bottom then grows past the 8 MiB buffer itself, asking for
    // 64 bytes more per extra word.
    inline Bytecode memory_code(
        uint64_t const main_words, uint64_t const depth = memory_depth,
        uint64_t const frame_size = memory_frame_size,
        uint64_t const bottom = memory_bottom)
    {
        Program p;
        unsigned slot = 0;
        for (uint64_t const word :
             {uint64_t{1}, depth, frame_size, bottom, uint64_t{1}}) {
            p.push(word);
            p.push(32 * slot++);
            p.ops({MSTORE});
        }
        if (main_words > 5) {
            p.push(0);
            p.push(32 * (main_words - 1));
            p.ops({MSTORE});
        }
        // CALL(GAS, callee, 0, 0, 160, 0, 0); POP; STOP
        p.push(0);
        p.push(0);
        p.push(memory_main_size);
        p.push(0);
        p.push(0);
        p.push(callee_address);
        p.ops({GAS, CALL, POP, STOP});
        return p.finish();
    }

    // Each transaction uses about 1.9 M gas of its 6.5 M limit (the descent
    // needs about 6.06 M under the all-but-one-64th rule): run_messages
    // checks that 28 of them fit a 60 M gas block. The first may grow the heap
    // by its grown buffer (at most 32 MiB, a power of two above twice 8 MiB)
    // and the EVM stacks of its 130 frames (32 KiB each).
    constexpr uint64_t memory_transactions = 28;
    constexpr uint64_t memory_transaction_gas = 6'500'000;
    constexpr size_t memory_warm_up_growth = size_t{40} << 20;
    // One call from main, one from each node, one leaf from the bottom.
    constexpr uint64_t memory_calls_per_transaction = 1 + memory_depth + 1;

    inline bool
    run_memory_transactions(VM &vm, std::span<SharedVarcode const> const mains)
    {
        auto const callee = memory_callee();
        AttackHost host{vm, callee};
        return run_messages(
                   vm,
                   host,
                   mains,
                   memory_transactions * memory_transaction_gas,
                   memory_transaction_gas,
                   memory_warm_up_growth,
                   CallStatus::Success) &&
               host.calls == memory_transactions * memory_calls_per_transaction;
    }

    // Every transaction grows the same total: one buffer serves them all.
    inline bool check_block_memory_growth(VM &vm)
    {
        auto const code = memory_code(5);
        SharedVarcode const main = insert_code(vm, code);
        return run_memory_transactions(vm, {&main, 1});
    }

    // Each transaction's total is one word above the last, so each growth
    // asks for 64 bytes more than any buffer released so far.
    inline bool check_block_rising_memory_growth(VM &vm)
    {
        std::vector<SharedVarcode> mains;
        for (uint64_t i = 0; i < memory_transactions; ++i) {
            auto const code = memory_code(6 + i);
            mains.push_back(insert_code(vm, code));
        }
        return run_memory_transactions(vm, mains);
    }

    // Two transactions at EIP-7825's cap, each holding 100 frames that shrink
    // from 296 KiB by 2,432 bytes a level, 18,272,000 bytes in all. The 32nd
    // frame passes the 8 MiB buffer at a total of 8,493,216 bytes and asks for
    // twice that, which the allocator rounds up to 32 MiB; the 85th passes
    // that request. Frames of one size could not: a gas model puts their
    // most under the cap near 16 MiB, short of the request. A growth that the
    // 32 MiB buffer still holds must stay in it: the first transaction grows
    // the heap by that buffer and the EVM stacks of its 103 frames, the second
    // not at all.
    constexpr uint64_t class_memory_depth = 100;
    constexpr uint64_t class_memory_frame_size = 296 * 1024;
    constexpr uint64_t class_memory_shrink = 2'432;
    constexpr uint64_t class_memory_bottom = 64;
    constexpr uint64_t class_memory_transactions = 2;

    inline bool check_transaction_memory_within_class(VM &vm)
    {
        auto const code = memory_code(
            5,
            class_memory_depth,
            class_memory_frame_size,
            class_memory_bottom);
        SharedVarcode const main = insert_code(vm, code);
        auto const callee = memory_callee(class_memory_shrink);
        AttackHost host{vm, callee};
        return run_messages(
                   vm,
                   host,
                   {&main, 1},
                   class_memory_transactions * message_gas_cap,
                   message_gas_cap,
                   memory_warm_up_growth,
                   CallStatus::Success) &&
               host.calls ==
                   class_memory_transactions * (1 + class_memory_depth + 1);
    }
}
