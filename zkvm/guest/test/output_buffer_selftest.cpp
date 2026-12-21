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

// Run the same nested EVM scenarios as the host VM tests, with the guest's
// VM, output-buffer mirrors and no-op free. No witness is needed.
#include <category/execution/ethereum/precompiles_impl.hpp>
#include <category/vm/runtime/output_buffer.hpp>
#include <test/vm/utils/return_data_scenarios.hpp>
#include <zkvm/core/zisk_alloc.hpp>
#include <zkvm/guest/test/heap_attack_cases.hpp>

#include <io-interface/zkvm_io.h>

#include <limits>

namespace
{
    bool check_shared_output_heap()
    {
        using namespace monad::vm::runtime;
        size_t const start = ZISK_BUMP_HEAP_POS;
        if (call_output_buffer.data != nullptr ||
            call_output_buffer.capacity != 0 ||
            monad::allocate_identity_output(0) != nullptr ||
            allocate_call_output(0, 0) != nullptr ||
            ZISK_BUMP_HEAP_POS != start) {
            return false;
        }
        size_t retained_capacities = 0;
        for (size_t const size : {size_t{1}, size_t{256}, size_t{257}}) {
            size_t const old_capacity = call_output_buffer.capacity;
            size_t const before = ZISK_BUMP_HEAP_POS;
            auto *const output = monad::allocate_identity_output(size);
            if (output != allocate_call_output(size, 1024) ||
                call_output_buffer.capacity < size) {
                return false;
            }
            if (call_output_buffer.capacity != old_capacity) {
                retained_capacities += call_output_buffer.capacity;
                size_t const aligned_before = (before + 15) & ~size_t{15};
                if (ZISK_BUMP_HEAP_POS !=
                    aligned_before + call_output_buffer.capacity) {
                    return false;
                }
            }
            else if (ZISK_BUMP_HEAP_POS != before) {
                return false;
            }
        }
        if (retained_capacities >= 2 * call_output_buffer.capacity ||
            ZISK_BUMP_HEAP_POS - start > retained_capacities + 15) {
            return false;
        }
        size_t const warm_heap = ZISK_BUMP_HEAP_POS;
        auto *const shared_data = call_output_buffer.data;
        for (unsigned i = 0; i < 4096; ++i) {
            constexpr size_t sizes[]{0, 1, 31, 32, 255, 256, 257, 511, 512};
            size_t const size = sizes[i % (sizeof(sizes) / sizeof(sizes[0]))];
            auto *const output = (i & 1) == 0
                                     ? monad::allocate_identity_output(size)
                                     : allocate_call_output(size, i % 1025);
            if (output != shared_data) {
                return false;
            }
            if (size != 0) {
                output[0] = 0x11;
                output[size - 1] = 0x22;
            }
        }
        return ZISK_BUMP_HEAP_POS == warm_heap &&
               call_output_buffer.data == shared_data;
    }
}

extern "C" void monad_zkvm_execute_witness()
{
    using namespace monad::vm;
    using namespace monad::vm::compiler;
    uint8_t const *input = nullptr;
    size_t input_size = 0;
    read_input(&input, &input_size);
    if (input_size != 0 && input[0] == 1) {
        (void)monad::allocate_identity_output(
            std::numeric_limits<size_t>::max());
        zkvm_halt(
            2); // The rounded-capacity guard must halt first, with code 1.
    }
    if (input_size != 0 && input[0] == 2) {
        // The entire guest RAM is 512 MiB; its heap is necessarily smaller.
        (void)monad::allocate_identity_output(size_t{512} * 1024 * 1024);
        zkvm_halt(2); // The bump allocator must reject this before any write.
    }
    VM vm;
    uint32_t failures = 0;
    unsigned case_index = 0;
    auto const check = [&](bool passed) {
        if (!passed) {
            failures |= uint32_t{1} << case_index;
        }
        ++case_index;
    };
    // Check the untouched pool first, before any EVM scenario allocates output.
    check(check_shared_output_heap());
    for (auto const relay_exit : {RETURN, REVERT}) {
        check(test::return_data::check_nested_outputs(
            vm, true, RETURN, relay_exit));
        for (auto const leaf_exit : {RETURN, REVERT}) {
            check(test::return_data::check_nested_outputs(
                vm, false, leaf_exit, relay_exit));
        }
    }
    for (auto const create_opcode : {CREATE, CREATE2}) {
        for (auto const init_exit : {RETURN, REVERT}) {
            check(test::return_data::check_create_outputs(
                vm, create_opcode, init_exit));
        }
    }
    check(test::return_data::check_sequential_result_copies(vm));
    for (auto const exit_opcode : {RETURN, REVERT}) {
        check(test::return_data::check_return_output_growth(
            vm, exit_opcode, true, exit_opcode == RETURN ? 4097 : 16385));
    }
    for (auto const exit_opcode : {RETURN, REVERT}) {
        check(test::return_data::check_mixed_output_sizes(vm, exit_opcode));
    }
    auto const before = runtime::call_output_buffer;
    check(
        test::return_data::check_empty_and_failed_outputs(vm) &&
        runtime::call_output_buffer.data == before.data &&
        runtime::call_output_buffer.capacity == before.capacity);
    // Block-scale attacks last: the heap must stop moving after one message.
    check(test::heap_attacks::check_block_identity_calls(vm));
    check(test::heap_attacks::check_block_return_calls(vm));
    check(test::heap_attacks::check_block_memory_growth(vm));
    check(test::heap_attacks::check_block_rising_memory_growth(vm));
    check(test::heap_attacks::check_transaction_memory_within_class(vm));
    // Marker distinguishes a completed self-test from an empty guest output.
    unsigned char output[32]{};
    __builtin_memcpy(output, &failures, sizeof(failures));
    output[4] = 'B';
    output[5] = 'U';
    output[6] = 'F';
    output[7] = '1';
    output[8] = static_cast<unsigned char>(case_index);
    write_output(output, sizeof(output));
}
