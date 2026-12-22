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

#include <category/core/assert.h>
#include <category/core/config.hpp>

#include <cstddef>
#include <memory>
#include <type_traits>
#include <vector>

MONAD_NAMESPACE_BEGIN

namespace zkvm
{
    // A stack of trivial records in blocks of N. Growth adds a block and never
    // moves a record: the guest's arena never frees, so a vector would leave
    // every smaller buffer behind and hold up to four times its records.
    // Blocks are kept for reuse when the stack shrinks.
    template <class T, size_t N>
    class BlockStack
    {
        static_assert(N != 0 && (N & (N - 1)) == 0);
        static_assert(std::is_trivially_copyable_v<T>);
        static_assert(std::is_trivially_destructible_v<T>);

        std::vector<T *> blocks_;
        // One past the last record, in the block that holds it (in the first
        // block if empty), and the end of that block.
        T *next_;
        T *limit_;
        // Records the stack holds once next_ reaches limit_.
        size_t full_{N};

        [[gnu::noinline]] void next_block()
        {
            size_t const index = full_ / N;
            if (index == blocks_.size()) {
                blocks_.push_back(std::allocator<T>{}.allocate(N));
            }
            next_ = blocks_[index];
            limit_ = next_ + N;
            full_ += N;
        }

    public:
        BlockStack()
            : blocks_{std::allocator<T>{}.allocate(N)}
            , next_{blocks_[0]}
            , limit_{next_ + N}
        {
        }

        ~BlockStack()
        {
            for (T *const block : blocks_) {
                std::allocator<T>{}.deallocate(block, N);
            }
        }

        BlockStack(BlockStack &&) = delete;
        BlockStack(BlockStack const &) = delete;
        BlockStack &operator=(BlockStack &&) = delete;
        BlockStack &operator=(BlockStack const &) = delete;

        [[nodiscard]] size_t size() const noexcept
        {
            return full_ - static_cast<size_t>(limit_ - next_);
        }

        void push_back(T const &record)
        {
            if (next_ == limit_) [[unlikely]] {
                next_block();
            }
            std::construct_at(next_, record);
            ++next_;
        }

        // The stack must not be empty.
        [[nodiscard]] T const &back() const noexcept
        {
            MONAD_DEBUG_ASSERT(size() != 0);
            return next_[-1];
        }

        // Keeps the first `size` records, at most size() of them.
        void truncate(size_t const size) noexcept
        {
            MONAD_DEBUG_ASSERT(size <= this->size());
            size_t const index = size == 0 ? 0 : (size - 1) / N;
            next_ = blocks_[index] + (size - index * N);
            limit_ = blocks_[index] + N;
            full_ = (index + 1) * N;
        }

        // The stack must not be empty.
        void pop_back() noexcept
        {
            MONAD_DEBUG_ASSERT(size() != 0);
            --next_;
            if (next_ == limit_ - N) [[unlikely]] {
                // The block is empty: the last record ends the one before it.
                truncate(size());
            }
        }
    };
}

MONAD_NAMESPACE_END
