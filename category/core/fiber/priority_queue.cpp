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

#include <category/core/fiber/priority_queue.hpp>

#include <category/core/assert.h>
#include <category/core/fiber/config.hpp>
#include <category/core/fiber/priority_properties.hpp>

#include <atomic>
#include <cstdint>

MONAD_FIBER_NAMESPACE_BEGIN

bool PriorityQueue::empty() const
{
    return queue_.empty() && idle_.empty() &&
           remote_.load(std::memory_order_relaxed) == nullptr;
}

context *PriorityQueue::pop(bool const idle_first)
{
    // Remote wakes compete by priority only once they are in queue_ or idle_
    if (remote_.load(std::memory_order_relaxed) != nullptr) {
        context *ctx = remote_.exchange(nullptr, std::memory_order_acquire);
        while (ctx != nullptr) {
            // Read the link first: once queued, ctx can run and be woken
            // again, which rewrites it
            context *const next =
                static_cast<PriorityProperties *>(ctx->get_properties())
                    ->next_remote_;
            push(ctx);
            ctx = next;
        }
    }
    context *ctx = nullptr;
    if (idle_first && idle_.try_pop(ctx)) {
        return ctx;
    }
    if (Entry entry; queue_.try_pop(entry)) {
        return entry.ctx;
    }
    return idle_.try_pop(ctx) ? ctx : nullptr;
}

void PriorityQueue::push(context *const ctx)
{
    auto const *const properties =
        static_cast<PriorityProperties const *>(ctx->get_properties());
    MONAD_ASSERT(properties); // TODO debug assert
    uint64_t const priority = properties->get_priority();
    if (priority == idle_priority) {
        idle_.push(ctx);
    }
    else {
        queue_.push({priority, ctx});
    }
}

void PriorityQueue::push_remote(context *const ctx) noexcept
{
    context *&next =
        static_cast<PriorityProperties *>(ctx->get_properties())->next_remote_;
    next = remote_.load(std::memory_order_relaxed);
    // Release, so pop() sees the link and everything the waker wrote before
    while (!remote_.compare_exchange_weak(
        next, ctx, std::memory_order_release, std::memory_order_relaxed)) {
    }
}

MONAD_FIBER_NAMESPACE_END
