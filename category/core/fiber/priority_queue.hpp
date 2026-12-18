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
#include <category/core/fiber/priority_properties.hpp>
#include <category/core/likely.h>

#include <boost/fiber/context.hpp>

#include <oneapi/tbb/concurrent_priority_queue.h>
#include <oneapi/tbb/concurrent_queue.h>

#include <atomic>

MONAD_FIBER_NAMESPACE_BEGIN

using boost::fibers::context;

class PriorityQueue final
{
    // A fiber is queued with a copy of its priority, which stays current
    // because a queued fiber's priority does not change (see
    // PriorityProperties), so comparisons need not load each fiber's
    // properties.
    struct Entry
    {
        uint64_t priority;
        context *ctx;
    };

    struct Compare
    {
        constexpr bool operator()(Entry const &e1, Entry const &e2) const
        {
            return e1.priority > e2.priority;
        }
    };

    alignas(64) oneapi::tbb::concurrent_priority_queue<Entry, Compare> queue_;

    // Fibers at idle_priority, oldest first. In queue_ they would come out
    // only when nothing else is queued; here pop() can take one first.
    alignas(64) oneapi::tbb::concurrent_queue<context *> idle_;

    // Fibers woken from threads that do not own them, linked through their
    // properties. Pushing here costs the waking thread one CAS, where
    // queue_.push() can make it wait while another thread runs queue_'s
    // pending operations. pop() moves them into queue_ or idle_; until it
    // has, other threads' pops do not see them, so a pop racing the move can
    // return a less urgent fiber than one still being moved. Each member
    // starts a cache line, so the CAS does not touch the others' lines.
    alignas(64) std::atomic<context *> remote_{nullptr};

public:
    bool empty() const;

    // The most urgent fiber, but with idle_first the oldest at idle_priority
    // if there is one
    context *pop(bool idle_first);

    void push(context *);

    // ctx must have PriorityProperties
    void push_remote(context *) noexcept;
};

MONAD_FIBER_NAMESPACE_END
