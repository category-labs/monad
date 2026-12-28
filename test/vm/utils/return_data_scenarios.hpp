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

#include <category/execution/ethereum/precompiles.hpp>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>
#include <test/vm/utils/test_message.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

namespace monad::vm::test::return_data
{
    using namespace compiler;

    using Bytecode = std::vector<uint8_t>;
    using TestTraits = EvmTraits<EvmRevision::Prague>;
    constexpr uint8_t leaf_address = 0x11;
    constexpr uint8_t relay_address = 0x12;

    // Distinct final bytes identify which call produced each copied word.
    inline void store_tag(Bytecode &code, uint8_t tag)
    {
        code.insert(code.end(), {PUSH1, tag, PUSH1, 128, MSTORE});
    }

    inline void
    call_and_copy(Bytecode &code, uint8_t callee, uint8_t output_offset)
    {
        // CALL with 32 input bytes at 128, and no automatic output copy.
        // RETURNDATACOPY must read the result after the callee has returned.
        code.insert(
            code.end(),
            {PUSH0,
             PUSH0,
             PUSH1,
             32,
             PUSH1,
             128,
             PUSH0,
             PUSH1,
             callee,
             GAS,
             CALL,
             POP,
             PUSH1,
             32,
             PUSH0,
             PUSH1,
             output_offset,
             RETURNDATACOPY});
    }

    struct NestedCallHost : Host
    {
        struct CompletedCall
        {
            int64_t depth;
            CallStatus status;
        };

        // Only the two test contracts exist. Avoid the general MockedHost's
        // map/tree dependencies, which are not provided by the guest runtime.
        Bytecode leaf_code;
        Bytecode relay_code;
        TxContext tx_context{};

        bool account_exists(Address const &) const override
        {
            return true;
        }

        bytes32_t get_storage(Address const &, bytes32_t const &) const override
        {
            MONAD_ABORT();
        }

        StorageStatus set_storage(
            Address const &, bytes32_t const &, bytes32_t const &) override
        {
            MONAD_ABORT();
        }

        uint256_t get_balance(Address const &) const override
        {
            return 0;
        }

        // Widen the numeric identifiers: Address(uint8_t) initializes raw
        // address bytes, whereas Address(uint64_t) writes the low identifier.
        std::span<uint8_t const> code_for(Address const &address) const
        {
            if (address == Address{uint64_t{leaf_address}}) {
                return leaf_code;
            }
            if (address == Address{uint64_t{relay_address}}) {
                return relay_code;
            }
            return {};
        }

        size_t get_code_size(Address const &address) const override
        {
            return code_for(address).size();
        }

        bytes32_t get_code_hash(Address const &) const override
        {
            MONAD_ABORT();
        }

        size_t copy_code(
            Address const &address, size_t offset, uint8_t *out,
            size_t size) const override
        {
            auto const code = code_for(address);
            if (offset >= code.size()) {
                return 0;
            }
            size_t const count = std::min(size, code.size() - offset);
            std::copy_n(code.data() + offset, count, out);
            return count;
        }

        bool selfdestruct(Address const &, Address const &) override
        {
            MONAD_ABORT();
        }

        TxContext const *get_tx_context() const override
        {
            return &tx_context;
        }

        bytes32_t get_block_hash(int64_t) const override
        {
            MONAD_ABORT();
        }

        void emit_log(
            Address const &, uint8_t const *, size_t, bytes32_t const[],
            size_t) override
        {
            MONAD_ABORT();
        }

        AccessStatus access_account(Address const &) override
        {
            return AccessStatus::Warm;
        }

        AccessStatus access_storage(Address const &, bytes32_t const &) override
        {
            MONAD_ABORT();
        }

        bytes32_t
        get_transient_storage(Address const &, bytes32_t const &) const override
        {
            MONAD_ABORT();
        }

        void set_transient_storage(
            Address const &, bytes32_t const &, bytes32_t const &) override
        {
            MONAD_ABORT();
        }

        PageStorageStatus
        update_page(Address const &, bytes32_t const &, StorageStatus) override
        {
            MONAD_ABORT();
        }

        VM &vm;

        explicit NestedCallHost(VM &engine)
            : vm{engine}
        {
        }

        std::vector<CompletedCall> completed;
        std::vector<byte_string> deployed_code;

        vm::Result call(Message const &message) noexcept override
        {
            if (message.code_address == Address{4}) {
                auto const input =
                    byte_string_view{message.input_data, message.input_size};
                auto const cost =
                    static_cast<int64_t>(identity_gas_cost(input));
                if (message.gas < cost) {
                    return vm::Result{CallStatus::OutOfGas};
                }
                auto const output = identity_execute(input);
                completed.push_back({message.depth, output.status_code});
                // The Result takes ownership of the buffer; the constructor
                // from data and size would copy it.
                return vm::Result{vm::RawResult{
                    .status_code = output.status_code,
                    .gas_left = message.gas - cost,
                    .gas_refund = 0,
                    .output_data = output.obuf,
                    .output_size = output.output_size,
                    .create_address = {}}};
            }
            if (message.kind == CallKind::Create ||
                message.kind == CallKind::Create2) {
                auto init_message = message;
                init_message.kind = CallKind::Call;
                init_message.recipient = Address{0x30};
                init_message.code_address = init_message.recipient;
                init_message.input_data = nullptr;
                init_message.input_size = 0;
                auto result = vm.execute_bytecode<TestTraits>(
                    *this,
                    &init_message,
                    {message.input_data, message.input_size});
                // Model the host boundary: deployed code is copied before
                // resuming EVM execution; successful CREATE has no return data.
                // This tests runtime lifetimes, not State's deployment logic.
                if (result.status_code == CallStatus::Success) {
                    deployed_code.emplace_back(
                        result.output_data, result.output_size);
                    return vm::Result{
                        CallStatus::Success, result.gas_left, 0, Address{0x30}};
                }
                return result;
            }
            auto const code = code_for(message.code_address);
            MONAD_ASSERT(!code.empty());
            auto result = vm.execute_bytecode<TestTraits>(
                *this, &message, {code.data(), code.size()});
            completed.push_back({message.depth, result.status_code});
            return result;
        }
    };

    inline bool check_nested_outputs(
        VM &vm, bool use_identity, uint8_t leaf_exit, uint8_t relay_exit)
    {
        NestedCallHost host{vm};
        uint8_t const callee = use_identity ? 4 : leaf_address;
        // The leaf echoes calldata, through either RETURN or REVERT.
        host.leaf_code = {
            PUSH0, CALLDATALOAD, PUSH0, MSTORE, PUSH1, 32, PUSH0, leaf_exit};

        Bytecode relay;
        store_tag(relay, 0xbb);
        call_and_copy(relay, callee, 0);
        // Reuse the same depth/buffer with different bytes. The first result
        // is already in relay memory and must survive this second call.
        store_tag(relay, 0xcc);
        call_and_copy(relay, callee, 32);
        relay.insert(relay.end(), {PUSH1, 64, PUSH0, relay_exit});
        host.relay_code.assign(relay.begin(), relay.end());

        Bytecode root;
        store_tag(root, 0xaa);
        call_and_copy(root, callee, 0);
        // A -> B -> leaf: the relay performs two nested calls. Its output
        // replaces root's return data, but not the earlier copy in memory.
        call_and_copy(root, relay_address, 32);
        // Copy the second word of the relay's 64-byte output as well.
        root.insert(
            root.end(),
            {PUSH1,
             32,
             PUSH1,
             32,
             PUSH1,
             64,
             RETURNDATACOPY,
             PUSH1,
             96,
             PUSH0,
             RETURN});

        test::TestMessage message;
        message->gas = 1'000'000;
        message->recipient = Address{0x20};
        auto const result =
            host.vm.execute_bytecode<TestTraits>(host, &*message, root);
        if (result.status_code != CallStatus::Success ||
            result.output_size != 96) {
            return false;
        }
        std::array<uint8_t, 96> expected{};
        expected[31] = 0xaa;
        expected[63] = 0xbb;
        expected[95] = 0xcc;
        if (!std::equal(expected.begin(), expected.end(), result.output_data) ||
            host.completed.size() != 4) {
            return false;
        }
        // REVERT exposes its data, while CALL reports failure.
        auto const leaf_status = leaf_exit == REVERT && !use_identity
                                     ? CallStatus::Revert
                                     : CallStatus::Success;
        if (host.completed[0].depth != 1 || host.completed[1].depth != 2 ||
            host.completed[2].depth != 2 || host.completed[3].depth != 1) {
            return false;
        }
        for (size_t i = 0; i < 3; ++i) {
            if (host.completed[i].status != leaf_status) {
                return false;
            }
        }
        return host.completed[3].status == (relay_exit == REVERT
                                                ? CallStatus::Revert
                                                : CallStatus::Success);
    }

    inline bool
    check_create_outputs(VM &vm, uint8_t create_opcode, uint8_t init_exit)
    {
        NestedCallHost host{vm};
        host.leaf_code = {
            PUSH0, CALLDATALOAD, PUSH0, MSTORE, PUSH1, 32, PUSH0, RETURN};
        Bytecode init_code;
        store_tag(init_code, 0xbb);
        call_and_copy(init_code, leaf_address, 0);
        init_code.insert(init_code.end(), {PUSH1, 32, PUSH0, init_exit});

        Bytecode root;
        store_tag(root, 0xaa);
        call_and_copy(root, leaf_address, 0);
        // Copy the embedded initcode into EVM memory at 128.
        root.insert(
            root.end(),
            {PUSH1,
             static_cast<uint8_t>(init_code.size()),
             PUSH1,
             0,
             PUSH1,
             128,
             CODECOPY});
        size_t const init_offset_immediate = root.size() - 4;
        if (create_opcode == CREATE2) {
            root.push_back(PUSH0); // salt, below CREATE2's other operands
        }
        root.insert(
            root.end(),
            {PUSH1,
             static_cast<uint8_t>(init_code.size()),
             PUSH1,
             128,
             PUSH0,
             create_opcode,
             POP,
             RETURNDATASIZE,
             PUSH1,
             96,
             MSTORE});
        if (init_exit == REVERT) {
            root.insert(
                root.end(), {PUSH1, 32, PUSH0, PUSH1, 32, RETURNDATACOPY});
        }
        // This call overwrites the initcode output. Any deployed code copy
        // and any revert bytes already copied into root memory must survive.
        store_tag(root, 0xcc);
        call_and_copy(root, leaf_address, 64);
        root.insert(root.end(), {PUSH1, 128, PUSH0, RETURN});
        if (root.size() > 255) {
            return false;
        }
        root[init_offset_immediate] = static_cast<uint8_t>(root.size());
        root.insert(root.end(), init_code.begin(), init_code.end());

        test::TestMessage message;
        message->gas = 1'000'000;
        message->recipient = Address{0x20};
        auto const result =
            vm.execute_bytecode<TestTraits>(host, &*message, root);
        if (result.status_code != CallStatus::Success ||
            result.output_size != 128) {
            return false;
        }
        std::array<uint8_t, 128> expected{};
        expected[31] = 0xaa;
        expected[95] = 0xcc;
        if (init_exit == REVERT) {
            expected[63] = 0xbb;
            expected[127] = 32;
        }
        if (!std::equal(expected.begin(), expected.end(), result.output_data)) {
            return false;
        }
        if (init_exit == REVERT) {
            return host.deployed_code.empty();
        }
        std::array<uint8_t, 32> expected_code{};
        expected_code[31] = 0xbb;
        return host.deployed_code.size() == 1 &&
               host.deployed_code[0].size() == 32 &&
               std::equal(
                   expected_code.begin(),
                   expected_code.end(),
                   host.deployed_code[0].begin());
    }

    inline bool check_sequential_result_copies(VM &vm)
    {
        NestedCallHost host{vm};
        Bytecode const echo{
            PUSH0, CALLDATALOAD, PUSH0, MSTORE, PUSH1, 32, PUSH0, RETURN};
        test::TestMessage message;
        message->gas = 1'000'000;
        std::array<uint8_t, 32> input{};
        input[31] = 0xdd;
        message->input_data = input.data();
        message->input_size = input.size();
        byte_string saved;
        {
            auto const result =
                vm.execute_bytecode<TestTraits>(host, &*message, echo);
            if (result.status_code != CallStatus::Success ||
                result.output_size != 32) {
                return false;
            }
            // System calls copy their result before starting another one.
            saved.assign(result.output_data, result.output_size);
        }
        input[31] = 0xee;
        auto const next =
            vm.execute_bytecode<TestTraits>(host, &*message, echo);
        return next.status_code == CallStatus::Success &&
               next.output_size == 32 &&
               std::equal(input.begin(), input.end(), next.output_data) &&
               saved.size() == 32 && saved[31] == 0xdd;
    }

    inline bool check_return_output_growth(
        VM &vm, uint8_t exit_opcode, bool require_reuse = false,
        size_t output_size = 4097)
    {
        NestedCallHost host{vm};
        test::TestMessage message;
        message->gas = 1'000'000;
        auto const status =
            exit_opcode == REVERT ? CallStatus::Revert : CallStatus::Success;
        byte_string saved;
        Bytecode small{
            PUSH1, 0xdd, PUSH0, MSTORE, PUSH1, 32, PUSH0, exit_opcode};
        {
            auto const result =
                vm.execute_bytecode<TestTraits>(host, &*message, small);
            if (result.status_code != status || result.output_size != 32) {
                return false;
            }
            saved.assign(result.output_data, result.output_size);
        }
        uint8_t const *grown_buffer;
        {
            // RETURN/REVERT must zero-fill a range beyond the current EVM
            // memory and grow the shared output allocation when necessary.
            MONAD_ASSERT(output_size <= 0xffff);
            Bytecode large{
                PUSH2,
                static_cast<uint8_t>(output_size >> 8),
                static_cast<uint8_t>(output_size),
                PUSH0,
                exit_opcode};
            auto const result =
                vm.execute_bytecode<TestTraits>(host, &*message, large);
            if (result.status_code != status ||
                result.output_size != output_size ||
                !std::all_of(
                    result.output_data,
                    result.output_data + result.output_size,
                    [](uint8_t byte) { return byte == 0; })) {
                return false;
            }
            grown_buffer = result.output_data;
        }
        small[1] = 0xee;
        auto const next =
            vm.execute_bytecode<TestTraits>(host, &*message, small);
        std::array<uint8_t, 32> expected{};
        expected[31] = 0xee;
        return next.status_code == status && next.output_size == 32 &&
               std::equal(expected.begin(), expected.end(), next.output_data) &&
               (!require_reuse || next.output_data == grown_buffer) &&
               saved.size() == 32 && saved[31] == 0xdd;
    }

    inline void push_size(Bytecode &code, size_t value)
    {
        MONAD_ASSERT(value <= 0xffff);
        code.insert(
            code.end(),
            {PUSH2,
             static_cast<uint8_t>(value >> 8),
             static_cast<uint8_t>(value)});
    }

    inline bool check_mixed_output_sizes(VM &vm, uint8_t leaf_exit)
    {
        for (size_t const size :
             {size_t{0},
              size_t{1},
              size_t{31},
              size_t{32},
              size_t{255},
              size_t{256},
              size_t{257},
              size_t{4095},
              size_t{4096},
              size_t{4097}}) {
            NestedCallHost host{vm};
            // Echo the full calldata, not just a word.
            host.leaf_code = {
                CALLDATASIZE,
                PUSH0,
                PUSH0,
                CALLDATACOPY,
                CALLDATASIZE,
                PUSH0,
                leaf_exit};
            std::vector<uint8_t> input(3 * size);
            Bytecode root;
            size_t const input_offset = 3 * size + 64;
            for (size_t call = 0; call < 3; ++call) {
                std::fill_n(
                    input.data() + call * size,
                    size,
                    static_cast<uint8_t>(0x11 * (call + 1)));
                // Reload each distinct input from the transaction calldata.
                push_size(root, size);
                push_size(root, call * size);
                push_size(root, input_offset);
                root.push_back(CALLDATACOPY);
                root.insert(
                    root.end(), {PUSH0, PUSH0}); // no automatic output copy
                push_size(root, size);
                push_size(root, input_offset);
                root.insert(
                    root.end(),
                    {PUSH0,
                     PUSH1,
                     call == 1 ? uint8_t{4} : leaf_address,
                     GAS,
                     CALL,
                     POP});
                push_size(root, size);
                root.push_back(PUSH0);
                push_size(root, call * size);
                root.push_back(RETURNDATACOPY);
            }
            push_size(root, 3 * size);
            root.insert(root.end(), {PUSH0, RETURN});
            test::TestMessage message;
            message->gas = 1'000'000;
            message->recipient = Address{0x20};
            message->input_data = input.data();
            message->input_size = input.size();
            auto const result =
                vm.execute_bytecode<TestTraits>(host, &*message, root);
            if (result.status_code != CallStatus::Success ||
                result.output_size != input.size()) {
                return false;
            }
            if (!input.empty() &&
                !std::equal(input.begin(), input.end(), result.output_data)) {
                return false;
            }
        }
        return true;
    }

    inline bool check_empty_and_failed_outputs(VM &vm)
    {
        NestedCallHost host{vm};
        test::TestMessage message;
        message->gas = 1'000'000;
        auto const identity_result = identity_execute({});
        if (identity_result.status_code != CallStatus::Success ||
            identity_result.obuf != nullptr ||
            identity_result.output_size != 0) {
            return false;
        }
        for (auto const exit_opcode : {RETURN, REVERT}) {
            // A zero-sized output ignores even an unrepresentable offset.
            Bytecode empty{PUSH0, PUSH4, 0xff, 0xff, 0xff, 0xff, exit_opcode};
            auto const result =
                vm.execute_bytecode<TestTraits>(host, &*message, empty);
            if (result.status_code != (exit_opcode == RETURN
                                           ? CallStatus::Success
                                           : CallStatus::Revert) ||
                result.output_data != nullptr || result.output_size != 0) {
                return false;
            }
        }
        for (Bytecode const &invalid :
             {Bytecode{
                  PUSH1, 1, PUSH4, 0x10, 0, 0, 0, RETURN}, // offset >= 2^28
              Bytecode{PUSH4, 0x10, 0, 0, 0, PUSH0, RETURN}}) { // size >= 2^28
            auto const result =
                vm.execute_bytecode<TestTraits>(host, &*message, invalid);
            if (result.status_code != CallStatus::OutOfGas ||
                result.output_data != nullptr || result.output_size != 0) {
                return false;
            }
        }
        message->gas = 50;
        // Larger than any earlier output: a buffer allocated for it shows.
        Bytecode unpaid_expansion{PUSH2, 0x80, 1, PUSH0, REVERT};
        auto const result =
            vm.execute_bytecode<TestTraits>(host, &*message, unpaid_expansion);
        return result.status_code == CallStatus::OutOfGas &&
               result.output_data == nullptr && result.output_size == 0;
    }

}
