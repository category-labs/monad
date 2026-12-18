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

#include <category/core/fiber/config.hpp>
#include <category/core/fiber/priority_task.hpp>

#include <boost/fiber/fiber.hpp>

#include <cstddef>
#include <cstdint>
#include <deque>
#include <functional>
#include <future>
#include <latch>
#include <memory>
#include <mutex>
#include <optional>
#include <utility>
#include <vector>

MONAD_FIBER_NAMESPACE_BEGIN

class FiberThreadPool;

/// FiberGroup represents a group of fibers that execute on a shared
/// FiberThreadPool. Multiple FiberGroup instances can coexist on the same
/// thread pool, allowing different components to have their own task queues
/// and fiber limits while sharing the underlying OS threads.
///
/// Each FiberGroup has:
/// - Its own queue for task submission
/// - Its own set of fibers that process tasks from the queue
/// - Reference to a shared FiberThreadPool for thread resources
///
/// The fibers in this group can migrate to any thread in the pool via
/// work-stealing through the shared PriorityQueue.
///
/// FiberGroup must be destroyed before the FiberThreadPool it references.
class FiberGroup final
{
    struct Worker;

    FiberThreadPool &pool_;

    // Guards tasks_, idle_, unfinished_, least_urgent_, closed_ and each
    // Worker's task, busy and idle
    std::mutex mutex_{};

    // Tasks no worker has taken yet, in submission order
    std::deque<PriorityTask> tasks_{};

    // Workers waiting for a task, the most recently idle last
    std::vector<Worker *> idle_{};

    // Tasks submitted and not finished, whether taken or not
    std::size_t unfinished_{0};

    // The least urgent priority submitted since unfinished_ was last 0, so no
    // unfinished task is less urgent
    uint64_t least_urgent_{0};

    bool closed_{false};

    std::vector<std::unique_ptr<Worker>> workers_{};

    std::promise<void> start_{};

    // Counted down by each worker as it starts
    std::latch workers_started_;

    friend class FiberThreadPool;

    FiberGroup(FiberThreadPool &pool, unsigned n_fibers);

    void push(PriorityTask);

    std::optional<PriorityTask> take(Worker &);

public:
    FiberGroup(FiberGroup const &) = delete;
    FiberGroup &operator=(FiberGroup const &) = delete;

    /// Returns once every task submitted before it began has run, whether or
    /// not its submit() has returned. A task submitted later, which only a
    /// task of this group may do, is destroyed without running.
    ~FiberGroup();

    template <typename F>
    void submit(uint64_t const priority, F &&task)
    {
        push(
            {priority, std::move_only_function<void()>(std::forward<F>(task))});
    }

    unsigned num_fibers() const
    {
        return static_cast<unsigned>(workers_.size());
    }
};

MONAD_FIBER_NAMESPACE_END
