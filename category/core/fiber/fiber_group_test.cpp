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
#include <category/core/fiber/fiber_thread_pool.hpp>
#include <category/core/fiber/priority_algorithm.hpp>

#include <category/core/test_util/gtest_signal_stacktrace_printer.hpp> // NOLINT

#include <gtest/gtest.h>

#ifdef __clang__
    #pragma clang diagnostic push
    #pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif
#include <boost/fiber/fiber.hpp>
#include <boost/fiber/future.hpp>
#include <boost/fiber/mutex.hpp>
#include <boost/fiber/operations.hpp>
#ifdef __clang__
    #pragma clang diagnostic pop
#endif

#include <atomic>
#include <chrono>
#include <cstdint>
#include <functional>
#include <future>
#include <latch>
#include <memory>
#include <mutex>
#include <set>
#include <thread>
#include <utility>

using namespace monad::fiber;

namespace
{
    // Runs `on_destroy` when the last (non-moved-from) instance is destroyed.
    // Captured by a task, it observes when the pool destroys that task.
    template <typename F>
    class OnDestruction
    {
        F on_destroy_;
        bool armed_{true};

    public:
        explicit OnDestruction(F on_destroy)
            : on_destroy_{std::move(on_destroy)}
        {
        }

        OnDestruction(OnDestruction &&other) noexcept
            : on_destroy_{std::move(other.on_destroy_)}
            , armed_{std::exchange(other.armed_, false)}
        {
        }

        OnDestruction &operator=(OnDestruction &&) = delete;

        ~OnDestruction()
        {
            if (armed_) {
                on_destroy_();
            }
        }
    };
}

// Tasks that would keep a failing test from ending give up after this long,
// far longer than the test takes when it passes
constexpr std::chrono::seconds give_up_after{10};

// Test that two fiber groups can share the same thread pool and submit work
// between each other without deadlock.
TEST(FiberGroup, shared_thread_pool_cross_submit)
{
    // Create a thread pool with 4 threads
    auto thread_pool = std::make_unique<FiberThreadPool>(4, true);

    // Create two fiber groups sharing the same thread pool
    auto group1 = thread_pool->create_fiber_group(2);
    auto group2 = thread_pool->create_fiber_group(2);

    std::atomic<int> group1_count{0};
    std::atomic<int> group2_count{0};
    std::atomic<int> cross_submit_count{0};

    // Submit work to group1 that will submit work to group2
    for (int i = 0; i < 10; ++i) {
        group1->submit(1, [&, i] {
            group1_count.fetch_add(1, std::memory_order_relaxed);

            // Submit work to group2 from within group1's fiber
            auto const promise =
                std::make_shared<boost::fibers::promise<int>>();
            auto future = promise->get_future();

            group2->submit(1, [&, i, promise] {
                group2_count.fetch_add(1, std::memory_order_relaxed);
                cross_submit_count.fetch_add(1, std::memory_order_relaxed);
                promise->set_value(i * 2);
            });

            // Wait for the result from group2
            auto const result = future.get();
            EXPECT_EQ(result, i * 2);
        });
    }

    // Also submit work directly to group2
    for (int i = 0; i < 5; ++i) {
        group2->submit(
            1, [&] { group2_count.fetch_add(1, std::memory_order_relaxed); });
    }

    // Wait for all work to complete by destroying the groups
    // (destructor waits for all fibers to finish)
    group1.reset();
    group2.reset();

    // Verify all work was executed
    EXPECT_EQ(group1_count.load(), 10);
    EXPECT_EQ(group2_count.load(), 15); // 10 from cross-submit + 5 direct
    EXPECT_EQ(cross_submit_count.load(), 10);
}

// Test that demonstrates the deadlock scenario that would occur if we
// didn't separate fiber groups
TEST(FiberGroup, multiple_groups_prevent_deadlock)
{
    // Create thread pool with limited threads
    auto thread_pool = std::make_unique<FiberThreadPool>(2, true);

    // Create two groups: one for "outer" work and one for "inner" work
    auto outer_group = thread_pool->create_fiber_group(2);
    auto inner_group = thread_pool->create_fiber_group(4);

    std::atomic<int> completed{0};

    // Submit multiple outer tasks that each spawn inner tasks
    // This simulates trace_block submitting to trace_tx_exec
    for (int i = 0; i < 4; ++i) {
        outer_group->submit(1, [&] {
            auto const promise =
                std::make_shared<boost::fibers::promise<void>>();
            auto const future = promise->get_future();

            // Submit inner work (like executing transactions)
            inner_group->submit(1, [&, promise] {
                // Simulate some work
                {
                    auto const deadline = std::chrono::steady_clock::now() +
                                          std::chrono::milliseconds(10);
                    while (std::chrono::steady_clock::now() < deadline) {
                        boost::this_fiber::yield();
                    }
                }
                promise->set_value();
            });

            // Wait for inner work to complete
            future.wait();
            completed.fetch_add(1, std::memory_order_relaxed);
        });
    }

    // Clean up groups (waits for completion)
    outer_group.reset();
    inner_group.reset();

    // All tasks should complete without deadlock
    EXPECT_EQ(completed.load(), 4);
}

// Test concurrent access to multiple fiber groups
TEST(FiberGroup, concurrent_multi_group_access)
{
    auto thread_pool = std::make_unique<FiberThreadPool>(4, true);

    auto group1 = thread_pool->create_fiber_group(8);
    auto group2 = thread_pool->create_fiber_group(8);
    auto group3 = thread_pool->create_fiber_group(8);

    std::atomic<int> total_work{0};
    constexpr int work_per_group = 100;

    // Submit work to all three groups concurrently
    auto submit_work = [&](FiberGroup &group) {
        for (int i = 0; i < work_per_group; ++i) {
            group.submit(
                1, [&] { total_work.fetch_add(1, std::memory_order_relaxed); });
        }
    };

    std::thread t1([&] { submit_work(*group1); });
    std::thread t2([&] { submit_work(*group2); });
    std::thread t3([&] { submit_work(*group3); });

    t1.join();
    t2.join();
    t3.join();

    // Wait for all work to complete
    group1.reset();
    group2.reset();
    group3.reset();

    EXPECT_EQ(total_work.load(), work_per_group * 3);
}

// A task, and everything it captured, must be destroyed as soon as it has run.
// Keeping it alive until the fiber takes its next task retains captured state
// indefinitely while the fiber is idle.
TEST(FiberGroup, task_destroyed_after_it_runs)
{
    std::promise<void> destroyed;
    auto const destroyed_future = destroyed.get_future();

    auto thread_pool = std::make_unique<FiberThreadPool>(2, true);
    auto group = thread_pool->create_fiber_group(2);

    group->submit(
        1, [guard = OnDestruction{[&destroyed] { destroyed.set_value(); }}] {});

    EXPECT_EQ(
        destroyed_future.wait_for(std::chrono::seconds(5)),
        std::future_status::ready);
}

// A task whose destructor blocks must not stall other tasks. If a fiber
// destroyed its previous task while dequeuing its next one, the destructor
// would run under the group's lock, with the dequeued task in hand, and
// neither that task nor any other could run until the destructor returned.
TEST(FiberGroup, blocking_task_destructor_does_not_stall_other_tasks)
{
    boost::fibers::mutex destructor_gate;
    std::atomic<bool> release_first{false};
    std::promise<void> first_started;
    std::promise<void> destructor_entered;
    std::promise<void> third_ran;

    auto thread_pool = std::make_unique<FiberThreadPool>(2, true);
    auto group = thread_pool->create_fiber_group(2);

    // Occupy one of the two fibers until released
    group->submit(1, [&] {
        first_started.set_value();
        while (!release_first.load(std::memory_order_acquire)) {
            boost::this_fiber::yield();
        }
    });
    first_started.get_future().wait();

    // Runs on the other fiber, whose destruction of it blocks while the gate
    // is held
    std::unique_lock<boost::fibers::mutex> gate{destructor_gate};
    OnDestruction blocking_guard{[&destructor_entered, &destructor_gate] {
        destructor_entered.set_value();
        std::lock_guard<boost::fibers::mutex> const lock{destructor_gate};
    }};
    group->submit(1, [guard = std::move(blocking_guard)] {});

    // Queue a task while the first fiber is still occupied, so only the second
    // fiber can take it, and free the first fiber only once the second is
    // blocked in the destructor. The first fiber must then be able to run it.
    // Neither wait may end the test early: the first fiber must be released
    // and the gate opened before the group is destroyed.
    auto const third_ran_future = third_ran.get_future();
    group->submit(1, [&third_ran] { third_ran.set_value(); });
    EXPECT_EQ(
        destructor_entered.get_future().wait_for(std::chrono::seconds(5)),
        std::future_status::ready);
    release_first.store(true, std::memory_order_release);

    EXPECT_EQ(
        third_ran_future.wait_for(std::chrono::seconds(5)),
        std::future_status::ready);

    gate.unlock();
    group.reset();
}

// Tasks queued in priority order while the pool's only thread is held run on
// at most three workers. They wait for running workers, and the idle workers
// they wake have idle_priority, so besides the worker that held the thread,
// only the one its yield() lets in takes any of them, and at most one more
// if PriorityAlgorithm's periodic idle-priority pick falls in these few picks.
TEST(FiberGroup, idle_workers_wait_behind_busy_ones)
{
    auto thread_pool = std::make_unique<FiberThreadPool>(1, true);
    auto group = thread_pool->create_fiber_group(16);

    std::latch queued{1};
    std::latch ran{8};
    std::set<boost::fibers::fiber::id> ran_on;
    group->submit(0, [&] { queued.wait(); });
    for (uint64_t i = 1; i <= 8; ++i) {
        group->submit(i, [&] {
            ran_on.insert(boost::this_fiber::get_id());
            ran.count_down();
        });
    }
    queued.count_down();
    ran.wait(); // before the destructor wakes the idle workers to exit
    group.reset();

    EXPECT_LE(ran_on.size(), 3u);
}

// A task more urgent than the running ones starts without waiting for them to
// finish or block, also when a still more urgent one came and went before it.
// Here they yield to each other until both have run, and give up after fewer
// turns than a fiber at idle_priority can wait. Only turns taken once
// submit() has returned count: until then this thread is still waking the
// worker.
TEST(FiberGroup, urgent_task_runs_while_less_urgent_ones_yield)
{
    auto thread_pool = std::make_unique<FiberThreadPool>(1, true);
    auto group = thread_pool->create_fiber_group(4);

    constexpr int max_turns = 100;
    static_assert(
        max_turns < static_cast<int>(PriorityAlgorithm::idle_pick_interval));
    std::latch running{2};
    std::atomic<int> submitted{0}; // urgent tasks whose submit() has returned
    std::atomic<int> urgent_ran{0};
    std::atomic<int> turns{0}; // taken while a submitted one has not run
    auto const yield_until_urgent_ran = [&] {
        running.count_down();
        while (urgent_ran < 2 && turns < max_turns) {
            if (urgent_ran < submitted) {
                ++turns;
            }
            boost::this_fiber::yield();
        }
    };
    group->submit(10, yield_until_urgent_ran);
    group->submit(10, yield_until_urgent_ran);
    running.wait();
    for (uint64_t const priority : {uint64_t{0}, uint64_t{5}}) {
        group->submit(priority, [&] { ++urgent_ran; });
        ++submitted;
        while (urgent_ran < submitted && turns < max_turns) {
            std::this_thread::yield();
        }
    }
    group.reset(); // runs every task to the end

    EXPECT_EQ(urgent_ran.load(), 2);
    EXPECT_LT(turns.load(), max_turns);
}

// Destroying a group waits for no other fibers, whether its workers wait for
// a task or were woken at idle_priority for one that a running worker took
// first. Here two tasks of another group yield to each other until the
// destructor returns. They give up after a time, not a number of turns: they
// take turns also while this thread, which runs the destructor, waits for a
// CPU.
TEST(FiberGroup, destruction_does_not_wait_behind_other_fibers)
{
    auto thread_pool = std::make_unique<FiberThreadPool>(1, true);
    auto group = thread_pool->create_fiber_group(4);
    auto other = thread_pool->create_fiber_group(2);

    std::atomic<bool> destroyed{false};
    std::atomic<bool> gave_up{false};
    auto const yield_until_destroyed = [&] {
        auto const deadline = std::chrono::steady_clock::now() + give_up_after;
        while (!destroyed) {
            if (std::chrono::steady_clock::now() > deadline) {
                gave_up = true;
                return;
            }
            boost::this_fiber::yield();
        }
    };
    // The thread is held while two tasks are queued and the other group's
    // tasks are submitted. So the worker that held it runs both queued tasks,
    // while those the tasks woke wait behind the other group's, which keep
    // the thread from going idle.
    std::latch release{1};
    std::latch ran{2};
    group->submit(0, [&] { release.wait(); });
    group->submit(1, [&] { ran.count_down(); });
    group->submit(2, [&] { ran.count_down(); });
    other->submit(10, yield_until_destroyed);
    other->submit(10, yield_until_destroyed);
    release.count_down();
    ran.wait();
    group.reset();
    destroyed = true;
    other.reset();

    EXPECT_FALSE(gave_up);
}

// A task submitted after destruction began does not run, so tasks that each
// submit a successor do not keep the destructor from returning.
TEST(FiberGroup, destruction_takes_no_new_tasks)
{
    auto thread_pool = std::make_unique<FiberThreadPool>(1, true);
    auto group = thread_pool->create_fiber_group(2);

    // reset() clears the pointer before the destructor runs
    FiberGroup *const same_group = group.get();
    auto const deadline = std::chrono::steady_clock::now() + give_up_after;
    std::atomic<bool> gave_up{false};
    std::function<void()> const submit_successor = [&] {
        if (std::chrono::steady_clock::now() > deadline) {
            gave_up = true;
            return;
        }
        same_group->submit(0, submit_successor);
    };
    group->submit(0, submit_successor);
    group.reset();

    EXPECT_FALSE(gave_up);
}

// The submit() that hands a task to an idle worker can still be waking that
// worker when the task has run, so the destructor destroys no worker before
// its wake has returned. One destroyed sooner shows only under
// ThreadSanitizer, as a race with the wake. Here this thread wakes the worker
// and a task of another group destroys the group once the task runs.
TEST(FiberGroup, destruction_destroys_no_worker_being_woken)
{
    auto thread_pool = std::make_unique<FiberThreadPool>(1, true);
    auto group = thread_pool->create_fiber_group(1);
    auto other = thread_pool->create_fiber_group(1);
    // The other group's worker has started, on the pool's only thread, so
    // the group's worker waits for a task by now and submit() wakes it

    boost::fibers::promise<void> task_started;
    std::atomic<bool> destroying{false};
    std::latch destroyed{1};
    other->submit(0, [&] {
        task_started.get_future().wait();
        destroying = true;
        group.reset();
        destroyed.count_down();
    });
    group->submit(1, [&] {
        task_started.set_value();
        // To the more urgent task above. Destruction then begins while this
        // task runs, so its worker finishes without waiting for a task
        // again: to wait, it would need the wake to have returned.
        boost::this_fiber::yield();
        EXPECT_TRUE(destroying);
    });
    // Before the group is destroyed, this thread does nothing the pool's
    // thread could see, such as destroying the other group: ThreadSanitizer
    // would take it to order the wake before the worker's destruction
    destroyed.wait();
    other.reset();
}
