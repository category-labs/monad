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

#pragma once

#include <category/core/assert.h>
#include <category/core/fiber/config.hpp>

#include <boost/fiber/context.hpp>
#include <boost/fiber/properties.hpp>

#include <cstdint>
#include <limits>

MONAD_FIBER_NAMESPACE_BEGIN

using boost::fibers::context;
using boost::fibers::fiber_properties;

// The least urgent priority. A fiber at it runs when its thread has nothing
// more urgent ready, or sooner: PriorityAlgorithm takes one ahead of the rest
// every so many picks, so it never waits indefinitely behind fibers that keep
// becoming ready.
inline constexpr uint64_t idle_priority = std::numeric_limits<uint64_t>::max();

// PriorityQueue orders a fiber by the priority it had when queued, so a
// fiber's priority changes only while it is not queued: set by the fiber
// itself as it runs, or by the thread about to wake it.
class PriorityProperties final : public fiber_properties
{
    friend class PriorityQueue;

    uint64_t priority_ = 0;

    // next fiber in PriorityQueue's list of remote wakes
    context *next_remote_ = nullptr;

public:
    explicit PriorityProperties(context *const ctx) noexcept
        : fiber_properties{ctx}
    {
    }

    [[gnu::always_inline]] uint64_t get_priority() const noexcept
    {
        return priority_;
    }

    // Only the running fiber sets its own priority
    [[gnu::always_inline]] void set_priority(uint64_t const priority) noexcept
    {
        MONAD_DEBUG_ASSERT(ctx_ == context::active());

        priority_ = priority;

        notify();
    }

    // For a blocked fiber, by the thread about to wake it: the priority the
    // wake queues it at
    void set_wake_priority(uint64_t const priority) noexcept
    {
        priority_ = priority;
    }

    // Set by awakened(), which a fiber launched with launch::dispatch can
    // block before reaching
    bool has_algorithm() const noexcept
    {
        return algo_ != nullptr;
    }
};

MONAD_FIBER_NAMESPACE_END
