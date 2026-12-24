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

// Test the guest mirrors directly, without linking the host precompiles.
// These are buffer-lifetime tests; the VM tests exercise CALL/RETURNDATACOPY.
#include <zkvm/category/execution/ethereum/precompiles_impl.hpp>
#include <zkvm/category/vm/runtime/output_buffer.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <span>
#include <vector>

// Assertions in the guest mirrors halt. A failed assertion must also stop
// this host-only test executable, rather than relying on a guest backend.
extern "C" [[noreturn]] void zkvm_halt(int)
{
    std::abort();
}

namespace
{
    // Real guest free() does nothing. Keep every allocation alive until all
    // tests finish, then release it on the host so leak sanitizers stay useful.
    struct GuestAllocations
    {
        std::vector<uint8_t *> buffers;

        uint8_t *keep(uint8_t *buffer)
        {
            if (std::find(buffers.begin(), buffers.end(), buffer) ==
                buffers.end()) {
                buffers.push_back(buffer);
            }
            return buffer;
        }

        ~GuestAllocations()
        {
            for (auto *buffer : buffers) {
                std::free(buffer);
            }
        }
    };

    GuestAllocations allocations;

    std::span<uint8_t const> identity(std::span<uint8_t const> input)
    {
        auto *output =
            allocations.keep(monad::allocate_identity_output(input.size()));
        auto const result = monad::identity_impl(
            {input.data(), input.size()}, {output, input.size()});
        return {result.data, result.size};
    }

    std::span<uint8_t const>
    return_or_revert(int64_t depth, std::span<uint8_t const> frame_memory)
    {
        auto *output =
            allocations.keep(monad::vm::runtime::allocate_call_output(
                frame_memory.size(), depth));
        std::memcpy(output, frame_memory.data(), frame_memory.size());
        return {output, frame_memory.size()};
    }

    void expect_bytes(
        std::span<uint8_t const> actual, std::span<uint8_t const> expected)
    {
        ASSERT_EQ(actual.size(), expected.size());
        EXPECT_TRUE(std::equal(actual.begin(), actual.end(), expected.begin()));
    }
}

TEST(GuestOutputBuffer, nested_identity_preserves_copied_return_data)
{
    std::array<uint8_t, 32> first_input;
    std::array<uint8_t, 32> nested_input;
    first_input.fill(0x11);
    nested_input.fill(0x22);

    auto const first_output = identity(first_input);
    std::array<uint8_t, 32> caller_memory;
    std::copy(first_output.begin(), first_output.end(), caller_memory.begin());

    // The caller starts another CALL, so first_output is no longer live.
    // Its child calls IDENTITY again and overwrites the shared buffer.
    auto const nested_output = identity(nested_input);
    EXPECT_EQ(nested_output.data(), first_output.data());
    expect_bytes(nested_output, nested_input);
    expect_bytes(caller_memory, first_input);

    // The child returns from its own EVM memory, not the IDENTITY buffer.
    std::array<uint8_t, 32> child_memory;
    std::copy(nested_output.begin(), nested_output.end(), child_memory.begin());
    auto const child_output = return_or_revert(1, child_memory);
    EXPECT_EQ(child_output.data(), nested_output.data());
    expect_bytes(child_output, nested_input);
    expect_bytes(caller_memory, first_input);
}

TEST(GuestOutputBuffer, identity_and_return_share_buffer_after_copy)
{
    std::array<uint8_t, 32> frame_memory;
    frame_memory.fill(0x33);
    auto const output = return_or_revert(2, frame_memory);
    std::array<uint8_t, 32> saved;
    std::copy(output.begin(), output.end(), saved.begin());

    std::array<uint8_t, 32> input;
    input.fill(0x44);
    auto const identity_output = identity(input);
    EXPECT_EQ(identity_output.data(), output.data());
    expect_bytes(identity_output, input);
    expect_bytes(saved, frame_memory);

    // No live producer reads the old output after this return.
    auto const next_output = return_or_revert(0, frame_memory);
    EXPECT_EQ(next_output.data(), identity_output.data());
    expect_bytes(next_output, frame_memory);
}

TEST(GuestOutputBuffer, nested_return_and_revert_reuse_buffer_after_copy)
{
    std::array<uint8_t, 32> grandchild_memory;
    grandchild_memory.fill(0x55);
    auto const grandchild_output = return_or_revert(2, grandchild_memory);

    // RETURN and REVERT share this allocation path. The VM integration tests
    // check both statuses. A parent must copy its child's output before its
    // own frame/environment is destroyed.
    std::array<uint8_t, 32> child_memory;
    std::copy(
        grandchild_output.begin(),
        grandchild_output.end(),
        child_memory.begin());
    // B has copied C's bytes into its own EVM memory. B now returns a
    // different word, so C's output may be overwritten but B's copy must not.
    child_memory[0] = 0x56;
    auto const child_output = return_or_revert(1, child_memory);
    EXPECT_EQ(child_output.data(), grandchild_output.data());
    expect_bytes(child_output, child_memory);
    EXPECT_EQ(child_memory.back(), 0x55);

    std::array<uint8_t, 32> parent_memory;
    std::copy(child_output.begin(), child_output.end(), parent_memory.begin());
    parent_memory[1] = 0x57;
    auto const parent_output = return_or_revert(0, parent_memory);
    EXPECT_EQ(parent_output.data(), child_output.data());
    expect_bytes(parent_output, parent_memory);
    EXPECT_EQ(child_memory[1], 0x55);
}

TEST(GuestOutputBuffer, sibling_reuse_and_growth_preserve_caller_memory)
{
    std::array<uint8_t, 32> first_memory;
    first_memory.fill(0x77);
    auto const first_output = return_or_revert(3, first_memory);
    std::array<uint8_t, 32> caller_memory;
    std::copy(first_output.begin(), first_output.end(), caller_memory.begin());

    std::array<uint8_t, 32> sibling_memory;
    sibling_memory.fill(0x88);
    auto const sibling_output = return_or_revert(3, sibling_memory);
    EXPECT_EQ(first_output.data(), sibling_output.data());
    expect_bytes(sibling_output, sibling_memory);
    expect_bytes(caller_memory, first_memory);

    auto const old_capacity = monad::vm::runtime::call_output_buffer.capacity;
    std::vector<uint8_t> large_memory(old_capacity + 1, 0x99);
    auto const grown_output = return_or_revert(3, large_memory);
    EXPECT_NE(grown_output.data(), sibling_output.data());
    expect_bytes(grown_output, large_memory);
    expect_bytes(caller_memory, first_memory);
}

TEST(GuestOutputBuffer, maximum_depth_and_parent_reuse_buffer_after_copy)
{
    std::array<uint8_t, 32> deepest_memory;
    deepest_memory.fill(0xaa);
    auto const deepest_output = return_or_revert(1024, deepest_memory);
    std::array<uint8_t, 32> parent_memory;
    std::copy(
        deepest_output.begin(), deepest_output.end(), parent_memory.begin());
    parent_memory[0] = 0xbb;
    auto const parent_output = return_or_revert(1023, parent_memory);
    EXPECT_EQ(deepest_output.data(), parent_output.data());
    expect_bytes(parent_output, parent_memory);
    EXPECT_EQ(deepest_memory[0], 0xaa);
}

TEST(GuestOutputBuffer, alternating_producers_cover_size_boundaries)
{
    for (size_t const size :
         {size_t{1},
          size_t{31},
          size_t{32},
          size_t{255},
          size_t{256},
          size_t{257},
          size_t{4095},
          size_t{4096},
          size_t{4097},
          size_t{65535},
          size_t{65536},
          size_t{65537}}) {
        SCOPED_TRACE(size);
        std::vector<uint8_t> input(size, 0xab);
        auto const first = identity(input);
        std::vector<uint8_t> saved(first.begin(), first.end());
        std::vector<uint8_t> frame_memory(size, 0xcd);
        auto const second = return_or_revert(1, frame_memory);
        EXPECT_EQ(second.data(), first.data());
        expect_bytes(second, frame_memory);
        expect_bytes(saved, input);
        expect_bytes(identity(input), input);
    }
}

TEST(GuestOutputBuffer, zero_size_does_not_grow_buffer)
{
    auto const capacity = monad::vm::runtime::call_output_buffer.capacity;
    auto *const data = monad::vm::runtime::call_output_buffer.data;
    EXPECT_EQ(monad::allocate_identity_output(0), data);
    EXPECT_EQ(monad::vm::runtime::allocate_call_output(0, 0), data);
    EXPECT_EQ(monad::vm::runtime::call_output_buffer.capacity, capacity);
}

TEST(
    GuestOutputBufferDeathTest,
    unrepresentable_capacity_is_rejected_before_allocation)
{
    EXPECT_DEATH(
        (void)monad::allocate_identity_output(
            std::numeric_limits<size_t>::max()),
        "");
    EXPECT_DEATH(
        (void)monad::vm::runtime::allocate_call_output(
            std::numeric_limits<size_t>::max(), 0),
        "");
}
