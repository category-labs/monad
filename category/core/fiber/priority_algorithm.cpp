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

#include <category/core/fiber/priority_algorithm.hpp>

#include <category/core/assert.h>
#include <category/core/fiber/config.hpp>
#include <category/core/fiber/priority_properties.hpp>
#include <category/core/fiber/priority_queue.hpp>
#include <category/core/likely.h>
#include <category/core/thread_idle.hpp>

#include <boost/assert.hpp>
#include <boost/fiber/context.hpp>
#include <boost/fiber/type.hpp>

#include <chrono>
#include <thread>

MONAD_FIBER_NAMESPACE_BEGIN

PriorityAlgorithm::PriorityAlgorithm(
    PriorityQueue &rqueue, bool const prevent_spin,
    ThreadIdleCounter *const idle_counter)
    : prevent_spin_(prevent_spin)
    , rqueue_{rqueue}
    , idle_counter_{idle_counter}
{
}

void PriorityAlgorithm::awakened(
    boost::fibers::context *const ctx, PriorityProperties &) noexcept
{
    if (MONAD_UNLIKELY(ctx->is_context(boost::fibers::type::pinned_context))) {
        lqueue_.push_back(*ctx);
    }
    else {
        ctx->detach();
        rqueue_.push(ctx);
        recent_ = true;
    }
}

bool PriorityAlgorithm::awakened_from_remote(
    boost::fibers::context *const ctx) noexcept
{
    // Runs on the waking thread, so it touches only the shared rqueue_, never
    // lqueue_ or recent_, which belong to the owning thread.
    MONAD_ASSERT(!ctx->is_context(boost::fibers::type::pinned_context));
    // A fiber started with launch::dispatch can block before awakened() has
    // given it properties; rqueue_ orders by them, so let the owner's
    // dispatcher schedule it.
    auto *const props = ctx->get_properties();
    if (!props) {
        return false;
    }
    // notify() needs the properties to point at the algorithm, which
    // Boost.Fiber arranges only on a local wake. Set it before the push,
    // after which another thread may resume ctx and read it.
    props->set_algorithm(this);
    ctx->detach();
    rqueue_.push(ctx);
    return true;
}

context *PriorityAlgorithm::pick_next() noexcept
{
    bool const idle_first = ++picks_ == idle_pick_interval;
    if (MONAD_UNLIKELY(idle_first)) {
        picks_ = 0;
    }
    context *ctx = rqueue_.pop(idle_first);
    if (prevent_spin_ && !ctx) {
        if (!recent_) {
            if (idle_counter_ != nullptr) {
                idle_counter_->mark_idle();
            }
            std::this_thread::sleep_for(std::chrono::microseconds(10));
        }
        recent_ = false;
    }
    if (MONAD_LIKELY(ctx)) {
        recent_ = true;
        context::active()->attach(ctx);
    }
    else if (!lqueue_.empty()) {
        ctx = &lqueue_.front();
        lqueue_.pop_front();
    }
    if (idle_counter_ != nullptr) {
        if (ctx != nullptr) {
            idle_counter_->mark_busy();
        }
        else {
            idle_counter_->mark_idle();
        }
    }
    return ctx;
}

bool PriorityAlgorithm::has_ready_fibers() const noexcept
{
    if (MONAD_LIKELY(!lqueue_.empty())) {
        return true;
    }
    return !rqueue_.empty();
}

MONAD_FIBER_NAMESPACE_END
