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

#include <category/core/fiber/fiber_group.hpp>

#include <category/core/assert.h>
#include <category/core/fiber/config.hpp>
#include <category/core/fiber/fiber_thread_pool.hpp>
#include <category/core/fiber/priority_properties.hpp>
#include <category/core/fiber/priority_task.hpp>

#include <boost/fiber/condition_variable.hpp>
#include <boost/fiber/fiber.hpp>
#include <boost/fiber/operations.hpp>
#include <boost/fiber/protected_fixedsize_stack.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <future>
#include <memory>
#include <mutex>
#include <optional>
#include <utility>
#include <vector>

MONAD_FIBER_NAMESPACE_BEGIN

struct FiberGroup::Worker
{
    PriorityProperties *properties;
    // Notified once the worker is taken off idle_
    boost::fibers::condition_variable_any wake{};
    // A task handed straight to this worker
    std::optional<PriorityTask> task{};
    // Running a task it took, until it asks for the next one
    bool busy{false};
    bool idle{false};
    boost::fibers::fiber fiber{};
};

FiberGroup::FiberGroup(FiberThreadPool &pool, unsigned const n_fibers)
    : pool_{pool}
    , workers_started_{static_cast<std::ptrdiff_t>(n_fibers)}
{
    MONAD_ASSERT(n_fibers);

    pool_.register_group();
    workers_.reserve(n_fibers);
    idle_.reserve(n_fibers); // so take() never allocates

    // Create fibers via bootstrap channel so they're created on a thread with
    // the proper scheduler configured.
    pool_.submit_bootstrap_task([this, n_fibers] {
        for (unsigned i = 0; i < n_fibers; ++i) {
            auto &worker = *workers_.emplace_back(
                std::make_unique<Worker>(new PriorityProperties{nullptr}));
            worker.fiber = boost::fibers::fiber{
                static_cast<boost::fibers::fiber_properties *>(
                    worker.properties),
                std::allocator_arg,
                boost::fibers::protected_fixedsize_stack{
                    static_cast<size_t>(8 * 1024 * 1024)},
                [this, &worker] {
                    workers_started_.count_down();
                    while (auto task = take(worker)) {
                        worker.properties->set_priority(task->priority);
                        boost::this_fiber::yield();
                        task->task();
                        // The task is destroyed here, as soon as it has run,
                        // and not under mutex_, where a destructor that
                        // blocks would stall the group
                    }
                }};
        }
        start_.set_value();
    });

    start_.get_future().wait();
    // Return once every worker has started: one still queued to start runs at
    // its initial priority, which push() cannot set as it does for a worker
    // waiting in take()
    workers_started_.wait();
}

FiberGroup::~FiberGroup()
{
    std::vector<Worker *> waiting;
    {
        std::lock_guard const lock{mutex_};
        closed_ = true;
        waiting.swap(idle_);
        // At the most urgent priority, so the joins below do not wait for
        // other fibers. A worker woken at idle_priority and not yet run is
        // not in idle_; PriorityAlgorithm runs it within a bounded number of
        // picks.
        for (Worker *const worker : waiting) {
            worker->idle = false;
            worker->properties->set_wake_priority(0);
        }
    }
    for (Worker *const worker : waiting) {
        worker->wake.notify_one();
    }

    while (workers_.size()) {
        Worker &worker = *workers_.back();
        worker.fiber.join();
        // The push() that woke the worker can still be in notify_one() when
        // the worker has finished. Calls on one condition variable exclude
        // each other, so this one returns once that one has.
        worker.wake.notify_one();
        workers_.pop_back();
    }

    pool_.unregister_group();
}

void FiberGroup::push(PriorityTask task)
{
    uint64_t const priority = task.priority;
    Worker *worker = nullptr;
    {
        std::lock_guard const lock{mutex_};
        // The destructor waits only for the tasks submitted before it began;
        // one submitted later is destroyed without running
        if (closed_) {
            return;
        }
        auto const wake_idle = [this](uint64_t wake_priority) {
            Worker *const woken = idle_.back();
            idle_.pop_back();
            woken->idle = false;
            woken->properties->set_wake_priority(wake_priority);
            return woken;
        };
        // A task less urgent than every unfinished one, such as each after
        // the first of a batch submitted in priority order, can wait for
        // them: it is queued for the workers running them, and wakes an idle
        // worker at idle_priority to take it if a thread has nothing more
        // urgent to run. Any other task may be needed before those workers
        // are free, so an idle worker takes it, woken at its priority.
        bool const can_wait = unfinished_ != 0 && priority > least_urgent_;
        if (!can_wait && !idle_.empty()) {
            worker = wake_idle(priority);
            worker->task = std::move(task);
        }
        else {
            // Before anything else changes, in case it throws
            tasks_.push_back(std::move(task));
            if (!idle_.empty()) {
                worker = wake_idle(idle_priority);
            }
        }
        least_urgent_ =
            unfinished_ == 0 ? priority : std::max(least_urgent_, priority);
        ++unfinished_;
    }
    if (worker != nullptr) {
        worker->wake.notify_one();
    }
}

std::optional<PriorityTask> FiberGroup::take(Worker &worker)
{
    std::unique_lock lock{mutex_};
    if (worker.busy) { // finished its task
        worker.busy = false;
        --unfinished_;
    }
    for (;;) {
        std::optional<PriorityTask> task = std::exchange(worker.task, {});
        if (!task && !tasks_.empty()) {
            task.emplace(std::move(tasks_.front()));
            tasks_.pop_front();
        }
        if (task) {
            worker.busy = true;
            return task;
        }
        if (closed_) {
            return std::nullopt;
        }
        if (!worker.idle) {
            worker.idle = true;
            idle_.push_back(&worker);
        }
        worker.wake.wait(lock);
    }
}

MONAD_FIBER_NAMESPACE_END
