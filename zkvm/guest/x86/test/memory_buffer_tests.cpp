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

// Use the guest allocator with the real Memory and Context ownership methods.
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/runtime/bin.hpp>
#include <category/vm/runtime/memory_buffer.hpp>
#include <category/vm/runtime/types.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <utility>
#include <vector>

extern "C" [[noreturn]] void zkvm_halt(int)
{
    std::abort();
}

using namespace monad::vm::runtime;

namespace
{
    using Traits = monad::EvmTraits<monad::EvmRevision::Cancun>;

    Context make_context(
        uint8_t *const handle, uint8_t *const data, uint32_t const capacity)
    {
        return Context{
            .host = nullptr,
            .gas_remaining = 0,
            .gas_refund = 0,
            .env = {},
            .memory = Memory{handle, data, capacity}};
    }

    class GuestMemoryBuffer : public ::testing::Test
    {
        std::vector<uint8_t *> allocations_;

    protected:
        void SetUp() override
        {
            std::fill(
                std::begin(spare_memory_buffers),
                std::end(spare_memory_buffers),
                SpareMemoryBuffer{});
            std::fill(
                std::begin(allocated_memory_buffers),
                std::end(allocated_memory_buffers),
                nullptr);
        }

        uint8_t *allocate(std::size_t const capacity)
        {
            auto *const data = allocate_memory_buffer(capacity);
            keep(data);
            return data;
        }

        void keep(uint8_t *const data)
        {
            if (std::find(allocations_.begin(), allocations_.end(), data) ==
                allocations_.end()) {
                allocations_.push_back(data);
            }
        }

        void grow(Context &context, uint32_t const new_size)
        {
            context.increase_capacity(
                context.memory.size, Bin<30>::unsafe_from(new_size));
            keep(context.memory.data_handle);
            context.memory.size = new_size;
        }

        bool is_spare(uint8_t const *data) const
        {
            return std::any_of(
                std::begin(spare_memory_buffers),
                std::end(spare_memory_buffers),
                [data](auto const &buffer) { return buffer.data == data; });
        }

        void TearDown() override
        {
            std::fill(
                std::begin(spare_memory_buffers),
                std::end(spare_memory_buffers),
                SpareMemoryBuffer{});
            std::fill(
                std::begin(allocated_memory_buffers),
                std::end(allocated_memory_buffers),
                nullptr);
            // Guest free is a no-op. Host tests reclaim all allocations,
            // including buffers discarded when the spare cache was full.
            for (auto *data : allocations_) {
                std::free(data - 32);
            }
        }
    };
}

TEST_F(GuestMemoryBuffer, smallest_fit_is_removed_from_spares_until_released)
{
    auto *const small = allocate(64);
    auto *const medium = allocate(128);
    auto *const large = allocate(256);
    release_memory_buffer(large);
    release_memory_buffer(small);
    release_memory_buffer(medium);

    EXPECT_EQ(allocate(32), small);
    EXPECT_EQ(allocate(96), medium);
    EXPECT_FALSE(is_spare(medium));
    EXPECT_EQ(allocate(160), large);
    auto *const other = allocate(96);
    EXPECT_NE(other, medium);
    EXPECT_NE(other, small);
    EXPECT_NE(other, large);
    release_memory_buffer(medium);
    EXPECT_EQ(allocate(96), medium);
}

TEST_F(GuestMemoryBuffer, reuse_preserves_physical_capacity_and_alignment)
{
    auto *const large = allocate(256);
    EXPECT_EQ(reinterpret_cast<uintptr_t>(large) % 32, 0u);
    std::memset(large, 0xa5, 256);
    release_memory_buffer(large);
    auto *const reused = allocate(32);
    ASSERT_EQ(reused, large);
    // The allocator does not initialize reused bytes; growth must do so.
    EXPECT_TRUE(std::all_of(
        reused, reused + 256, [](uint8_t byte) { return byte == 0xa5; }));
    release_memory_buffer(reused);
    EXPECT_EQ(allocate(256), large);
}

TEST_F(GuestMemoryBuffer, rising_requests_reuse_their_power_of_two_class)
{
    // Each transaction's growth asks for a word more than the last; all fall
    // in the 256-byte class, so the first buffer serves them all.
    auto *const first = allocate(160);
    for (std::size_t request = 192; request <= 256; request += 32) {
        release_memory_buffer(first);
        EXPECT_EQ(allocate(request), first);
    }
    release_memory_buffer(first);
    auto *const next_class = allocate(288);
    EXPECT_NE(next_class, first);
    EXPECT_TRUE(is_spare(first));
}

TEST_F(GuestMemoryBuffer, full_cache_keeps_larger_buffers)
{
    std::array<uint8_t *, 8> buffers;
    for (std::size_t i = 0; i < buffers.size(); ++i) {
        buffers[i] = allocate(64 + 32 * i);
    }
    auto *const larger = allocate(512);
    auto *const smaller = allocate(32);
    // The smallest sits in the middle, so that eviction has to look for it.
    auto *const smallest = buffers[0];
    std::swap(buffers[0], buffers[3]);
    for (auto *buffer : buffers) {
        release_memory_buffer(buffer);
    }
    release_memory_buffer(smaller);
    EXPECT_FALSE(is_spare(smaller));
    release_memory_buffer(larger);
    EXPECT_FALSE(is_spare(smallest));
    EXPECT_TRUE(is_spare(larger));
    EXPECT_EQ(memory_buffer_capacity(allocate(64)), 128u);
}

TEST_F(
    GuestMemoryBuffer,
    nested_growth_preserves_call_data_and_transfers_ownership)
{
    alignas(32) std::array<uint8_t, 128> pool{};
    Context parent = make_context(pool.data(), pool.data(), pool.size());
    parent.memory.size = 32;
    std::memset(pool.data(), 0x44, 32);
    grow(parent, 160);
    auto *const parent_growth = parent.memory.data_handle;
    EXPECT_TRUE(
        std::all_of(parent_growth, parent_growth + 32, [](uint8_t byte) {
            return byte == 0x44;
        }));
    EXPECT_TRUE(
        std::all_of(parent_growth + 32, parent_growth + 320, [](uint8_t byte) {
            return byte == 0;
        }));
    std::memset(parent_growth, 0x44, 160);

    Context child = make_context(parent_growth, parent_growth + 160, 160);
    child.memory.size = 32;
    std::memset(child.memory.data, 0x55, 32);
    auto const *call_data = parent_growth;
    child.memory.release();
    EXPECT_FALSE(is_spare(parent_growth));

    // The parent's 512-byte buffer still holds the child's first growth: the
    // child extends it in place, zeroing the stale bytes it adds.
    std::memset(parent_growth + 320, 0xa5, 192);
    grow(child, 256);
    ASSERT_EQ(child.memory.data_handle, parent_growth);
    EXPECT_EQ(child.memory.capacity, 352u);
    EXPECT_FALSE(is_spare(parent_growth));
    EXPECT_TRUE(std::all_of(
        child.memory.data + 32, parent_growth + 512, [](uint8_t byte) {
            return byte == 0;
        }));
    grow(child, 1024);
    auto *const second_child_growth = child.memory.data_handle;
    EXPECT_NE(second_child_growth, parent_growth);
    EXPECT_FALSE(is_spare(parent_growth));
    EXPECT_TRUE(std::all_of(
        call_data, call_data + 160, [](uint8_t byte) { return byte == 0x44; }));
    EXPECT_TRUE(std::all_of(
        child.memory.data, child.memory.data + 32, [](uint8_t byte) {
            return byte == 0x55;
        }));
    EXPECT_TRUE(std::all_of(
        child.memory.data + 32, second_child_growth + 2368, [](uint8_t byte) {
            return byte == 0;
        }));

    child.return_to<Traits>(&parent);
    EXPECT_EQ(child.memory.data_handle, nullptr);
    EXPECT_EQ(parent.memory.data_handle, second_child_growth);
    EXPECT_EQ(parent.memory.data, second_child_growth);
    EXPECT_EQ(parent.memory.capacity, 2368u);
    EXPECT_TRUE(is_spare(parent_growth));
    EXPECT_FALSE(is_spare(second_child_growth));
    EXPECT_TRUE(std::all_of(
        parent.memory.data, parent.memory.data + 160, [](uint8_t byte) {
            return byte == 0x44;
        }));
    EXPECT_TRUE(std::all_of(
        parent.memory.data + 160, parent.memory.data + 1184, [](uint8_t byte) {
            return byte == 0;
        }));

    // Only transaction completion releases the adopted live buffer.
    parent.return_to<Traits>(nullptr);
    EXPECT_EQ(parent.memory.data_handle, nullptr);
    EXPECT_TRUE(is_spare(second_child_growth));

    // Reuse that larger physical buffer for a smaller requested capacity.
    // Stale bytes inside the requested range must all be reinitialized.
    std::memset(second_child_growth, 0xa5, 2368);
    Context next = make_context(pool.data(), pool.data(), pool.size());
    grow(next, 1024);
    EXPECT_EQ(next.memory.data_handle, second_child_growth);
    EXPECT_EQ(next.memory.capacity, 2048u);
    EXPECT_TRUE(std::all_of(
        next.memory.data, next.memory.data + 2048, [](uint8_t byte) {
            return byte == 0;
        }));
    next.return_to<Traits>(nullptr);
}

TEST_F(GuestMemoryBuffer, growth_within_the_class_extends_in_place)
{
    // The pool starts 32 bytes into its storage: GCC 15 cannot see that
    // memory_buffer_capacity reads no header before a buffer it did not
    // record, and rejects such a read before a lone array (-Warray-bounds).
    alignas(32) std::array<uint8_t, 32 + 128> storage{};
    auto *const pool = storage.data() + 32;
    Context context = make_context(pool, pool, 128);
    // The pool's buffer is not the allocator's: growing past it allocates.
    grow(context, 160);
    auto *const buffer = context.memory.data_handle;
    EXPECT_NE(buffer, pool);
    EXPECT_EQ(memory_buffer_capacity(pool), 0u);
    EXPECT_EQ(memory_buffer_capacity(buffer), 512u);
    EXPECT_EQ(context.memory.capacity, 320u);
    std::memset(buffer, 0x44, 160);
    // Stale bytes past the capacity, as a reused buffer may hold.
    std::memset(buffer + 320, 0xa5, 192);

    // Up to the last byte of its class.
    grow(context, 512);
    ASSERT_EQ(context.memory.data_handle, buffer);
    EXPECT_EQ(context.memory.capacity, 512u);
    EXPECT_TRUE(std::all_of(
        buffer, buffer + 160, [](uint8_t byte) { return byte == 0x44; }));
    EXPECT_TRUE(std::all_of(
        buffer + 160, buffer + 512, [](uint8_t byte) { return byte == 0; }));

    // Past its class, the frame allocates again and releases its buffer.
    grow(context, 640);
    auto *const larger = context.memory.data_handle;
    EXPECT_NE(larger, buffer);
    EXPECT_TRUE(is_spare(buffer));
    EXPECT_EQ(memory_buffer_capacity(larger), 2048u);
    EXPECT_EQ(context.memory.capacity, 1280u);
    EXPECT_TRUE(std::all_of(
        larger, larger + 160, [](uint8_t byte) { return byte == 0x44; }));
    EXPECT_TRUE(std::all_of(
        larger + 160, larger + 1280, [](uint8_t byte) { return byte == 0; }));

    context.return_to<Traits>(nullptr);
    EXPECT_TRUE(is_spare(larger));
}
