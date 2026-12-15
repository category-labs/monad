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

#include <category/core/fiber/priority_pool.hpp>
#include <category/core/fiber/run_all.hpp>

#include <boost/fiber/future/promise.hpp>

#include <gtest/gtest.h>

#include <array>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <future>
#include <memory>
#include <utility>

using namespace monad::fiber;
using namespace std::chrono_literals;

namespace
{
    struct TaskError
    {
        size_t index;
    };

    struct SubmitError
    {
    };

    struct FailingGroup
    {
        FiberGroup &group;
        std::promise<void> &rejected;

        template <typename F>
        void submit(uint64_t const priority, F &&task)
        {
            if (priority == 2) {
                rejected.set_value();
                throw SubmitError{};
            }
            group.submit(priority, std::forward<F>(task));
        }
    };
}

TEST(FiberRunAll, empty)
{
    PriorityPool pool{1, 1, true};
    run_all(
        pool.fiber_group(),
        0,
        [](size_t) { ADD_FAILURE() << "Task called"; },
        [](size_t const i) {
            ADD_FAILURE() << "Priority called";
            return i;
        });
}

TEST(FiberRunAll, waits_for_blocked_task_before_rethrowing)
{
    // One worker fiber guarantees task 0 has signalled its failure before
    // task 1 reaches the gate.
    boost::fibers::promise<void> release;
    auto gate = release.get_future();
    std::promise<void> blocked;
    std::atomic<bool> finished{false};
    auto const task = [&](size_t const i) {
        if (i == 0) {
            throw TaskError{i};
        }
        blocked.set_value();
        gate.wait();
        finished = true;
    };
    PriorityPool pool{1, 1, true};
    auto result = std::async(
        std::launch::async, [&] { run_all(pool.fiber_group(), 2, task); });

    EXPECT_EQ(blocked.get_future().wait_for(5s), std::future_status::ready);
    EXPECT_EQ(result.wait_for(50ms), std::future_status::timeout);
    release.set_value();
    EXPECT_THROW(result.get(), TaskError);
    // The exception is delivered only after the other task's write.
    EXPECT_TRUE(finished.load());
}

TEST(FiberRunAll, lowest_index_wins_when_higher_index_finishes_first)
{
    boost::fibers::promise<void> higher_finished;
    auto higher = higher_finished.get_future();
    std::array<size_t, 3> priorities{};
    PriorityPool pool{2, 2, true};
    try {
        run_all(
            pool,
            3,
            [&](size_t const i) {
                if (i == 0) {
                    higher.wait();
                    throw TaskError{i};
                }
                if (i == 1) {
                    throw TaskError{i};
                }
                // The first worker is blocked in task 0. The second worker
                // picks up task 2 only after signalling task 1's exception.
                higher_finished.set_value();
            },
            [&](size_t const i) {
                priorities[i] = 10 - i;
                return priorities[i];
            });
        ADD_FAILURE() << "Expected a task exception";
    }
    catch (TaskError const &error) {
        EXPECT_EQ(error.index, 0u);
    }
    EXPECT_EQ(priorities, (std::array<size_t, 3>{10, 9, 8}));
}

TEST(FiberRunAll, drains_accepted_tasks_and_rethrows_submission_error)
{
    boost::fibers::promise<void> release;
    auto gate = release.get_future();
    std::promise<void> rejected;
    std::atomic<unsigned> completions{0};
    auto const task = [&](size_t const i) {
        EXPECT_LT(i, 2u);
        if (i == 0) {
            throw TaskError{i};
        }
        gate.wait();
        ++completions;
    };
    PriorityPool pool{1, 1, true};
    FailingGroup group{pool.fiber_group(), rejected};
    auto result =
        std::async(std::launch::async, [&] { run_all(group, 4, task); });

    EXPECT_EQ(rejected.get_future().wait_for(5s), std::future_status::ready);
    EXPECT_EQ(result.wait_for(50ms), std::future_status::timeout);
    release.set_value();
    EXPECT_THROW(result.get(), SubmitError);
    EXPECT_EQ(completions.load(), 1u);
}

TEST(FiberRunAll, temporary_move_only_task_can_release_caller_state_after_join)
{
    PriorityPool pool{2, 4, true};
    for (size_t n = 0; n < 128; ++n) {
        std::array<size_t, 4> results{};
        run_all(
            pool.fiber_group(),
            results.size(),
            [&results, value = std::make_unique<size_t>(n)](size_t const i) {
                results[i] = *value + i;
            });
        EXPECT_EQ(results, (std::array<size_t, 4>{n, n + 1, n + 2, n + 3}));
    }
}
