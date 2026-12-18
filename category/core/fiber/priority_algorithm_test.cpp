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

#include <category/core/fiber/priority_algorithm.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/fiber/priority_properties.hpp>
#include <category/core/fiber/priority_queue.hpp>

#include <category/core/test_util/gtest_signal_stacktrace_printer.hpp> // NOLINT

#include <gtest/gtest.h>

#include <boost/fiber/buffered_channel.hpp>
#include <boost/fiber/channel_op_status.hpp>
#include <boost/fiber/fiber.hpp>
#include <boost/fiber/operations.hpp>
#include <boost/fiber/policy.hpp>
#include <boost/fiber/properties.hpp>

#include <atomic>
#include <cstdint>
#include <latch>
#include <memory>
#include <thread>
#include <vector>

TEST(PriorityAlgorithm, remote_wakes_run_elsewhere_in_priority_order)
{
    using monad::fiber::PriorityProperties;
    monad::fiber::PriorityQueue queue;
    boost::fibers::buffered_channel<int> urgent_channel{2};
    boost::fibers::buffered_channel<int> other_channel{2};
    boost::fibers::buffered_channel<int> middle_channel{2};
    std::latch waiting{1};
    std::latch other_queued{1};
    std::latch urgent_queued{1};
    std::latch owner_blocked{1};
    std::latch release_owner{1};
    std::vector<int> order;

    std::thread owner([&] {
        boost::fibers::use_scheduling_algorithm<
            monad::fiber::PriorityAlgorithm>(queue);
        auto wait = [&](auto &channel, uint64_t priority) {
            boost::this_fiber::properties<PriorityProperties>().set_priority(
                priority);
            int id = 0;
            EXPECT_EQ(
                channel.pop(id), boost::fibers::channel_op_status::success);
            order.push_back(id);
        };
        boost::fibers::fiber urgent([&] { wait(urgent_channel, 1); });
        boost::fibers::fiber other([&] { wait(other_channel, 10); });
        boost::fibers::fiber middle([&] { wait(middle_channel, 5); });
        boost::this_fiber::yield(); // all three workers block before main
        waiting.count_down();

        other_queued.wait();
        urgent_queued.wait();
        EXPECT_EQ(
            middle_channel.push(2), boost::fibers::channel_op_status::success);
        owner_blocked.count_down();
        release_owner.wait();
        urgent.join();
        other.join();
        middle.join();
    });

    waiting.wait();
    EXPECT_EQ(other_channel.push(3), boost::fibers::channel_op_status::success);
    other_queued.count_down();
    EXPECT_EQ(
        urgent_channel.push(1), boost::fibers::channel_op_status::success);
    urgent_queued.count_down();
    owner_blocked.wait();
    std::thread helper([&] {
        boost::fibers::use_scheduling_algorithm<
            monad::fiber::PriorityAlgorithm>(queue);
        boost::this_fiber::yield();
    });
    helper.join();
    EXPECT_EQ(order, (std::vector<int>{1, 2, 3}));
    release_owner.count_down();
    owner.join();
}

// A fiber started with launch::dispatch runs before awakened() has seen it,
// so properties supplied at construction do not point at the algorithm when
// it blocks. After a wake from another thread its set_priority() calls
// notify(), where Boost.Fiber asserts that they do.
TEST(PriorityAlgorithm, remote_wake_of_dispatched_fiber_with_properties)
{
    using monad::fiber::PriorityProperties;
    monad::fiber::PriorityQueue queue;
    boost::fibers::buffered_channel<int> channel{2};
    std::latch blocked{1};
    int got = 0;

    std::thread owner([&] {
        boost::fibers::use_scheduling_algorithm<
            monad::fiber::PriorityAlgorithm>(queue);
        auto *const props = new PriorityProperties{nullptr};
        boost::fibers::fiber f{
            boost::fibers::launch::dispatch,
            static_cast<boost::fibers::fiber_properties *>(props),
            [&, props] {
                int v = 0;
                EXPECT_EQ(
                    channel.pop(v), boost::fibers::channel_op_status::success);
                props->set_priority(7);
                got = v;
            }};
        blocked.count_down(); // dispatch ran the fiber until it blocked
        f.join();
    });

    blocked.wait();
    EXPECT_EQ(channel.push(42), boost::fibers::channel_op_status::success);
    owner.join();
    EXPECT_EQ(got, 42);
}

// Started without properties, such a fiber has none when it blocks, and the
// shared queue orders by them. Its owner thread schedules that wake, and
// awakened() gives it properties.
TEST(PriorityAlgorithm, remote_wake_of_dispatched_fiber_without_properties)
{
    using monad::fiber::PriorityProperties;
    monad::fiber::PriorityQueue queue;
    boost::fibers::buffered_channel<int> channel{2};
    std::latch blocked{1};
    int got = 0;

    std::thread owner([&] {
        boost::fibers::use_scheduling_algorithm<
            monad::fiber::PriorityAlgorithm>(queue);
        boost::fibers::fiber f{
            boost::fibers::launch::dispatch, [&] {
                int v = 0;
                EXPECT_EQ(
                    channel.pop(v), boost::fibers::channel_op_status::success);
                boost::this_fiber::properties<PriorityProperties>()
                    .set_priority(7);
                got = v;
            }};
        blocked.count_down(); // dispatch ran the fiber until it blocked
        f.join();
    });

    blocked.wait();
    EXPECT_EQ(channel.push(42), boost::fibers::channel_op_status::success);
    owner.join();
    EXPECT_EQ(got, 42);
}

// A fiber launched with launch::dispatch runs before awakened() has seen it,
// so properties supplied at construction have no algorithm yet, and its next
// set_priority() calls notify(), which Boost asserts has one. So its first
// remote wake goes to the owner, whose awakened() sets it, not to another
// thread.
TEST(PriorityAlgorithm, first_remote_wake_of_dispatched_fiber_goes_to_owner)
{
    using monad::fiber::PriorityProperties;
    monad::fiber::PriorityQueue queue;
    boost::fibers::buffered_channel<int> channel{2};
    std::latch blocked{1};
    std::latch release_owner{1};
    std::thread::id resumed_on;
    uint64_t priority = 0;

    std::thread owner([&] {
        boost::fibers::use_scheduling_algorithm<
            monad::fiber::PriorityAlgorithm>(queue);
        auto *const properties = new PriorityProperties{nullptr};
        boost::fibers::fiber worker{
            boost::fibers::launch::dispatch,
            static_cast<boost::fibers::fiber_properties *>(properties),
            [&] {
                int id = 0;
                EXPECT_EQ(
                    channel.pop(id), boost::fibers::channel_op_status::success);
                resumed_on = std::this_thread::get_id();
                properties->set_priority(7);
                priority = properties->get_priority();
            }};
        blocked.count_down(); // dispatch ran the worker until it blocked
        release_owner.wait();
        worker.join();
    });

    blocked.wait();
    EXPECT_EQ(channel.push(1), boost::fibers::channel_op_status::success);
    std::thread helper([&] {
        boost::fibers::use_scheduling_algorithm<
            monad::fiber::PriorityAlgorithm>(queue);
        boost::this_fiber::yield(); // finds nothing to run
    });
    helper.join();
    release_owner.count_down();
    std::thread::id const owner_id = owner.get_id();
    owner.join();
    EXPECT_EQ(resumed_on, owner_id);
    EXPECT_EQ(priority, 7u);
}

// A fiber at idle_priority runs within a bounded number of picks while more
// urgent fibers keep becoming ready. Here two yield to each other until it
// has run, and give up only after many turns.
TEST(PriorityAlgorithm, idle_priority_fiber_runs_while_others_yield)
{
    using monad::fiber::PriorityAlgorithm;
    using monad::fiber::PriorityProperties;
    constexpr int max_turns = 10000;
    std::latch running{2};
    std::atomic<bool> waiting{false}; // at idle_priority
    std::atomic<bool> idle_ran{false};
    std::atomic<int> turns{0}; // taken while waiting
    {
        monad::fiber::PriorityPool pool{1, 3};
        auto const yield_until_idle_ran = [&] {
            running.count_down();
            while (!idle_ran && turns < max_turns) {
                if (waiting) {
                    ++turns;
                }
                boost::this_fiber::yield();
            }
        };
        pool.submit(10, yield_until_idle_ran);
        pool.submit(10, yield_until_idle_ran);
        running.wait();
        pool.submit(0, [&] {
            boost::this_fiber::properties<PriorityProperties>().set_priority(
                monad::fiber::idle_priority);
            waiting = true;
            boost::this_fiber::yield(); // queued behind both
            idle_ran = true;
        });
    } // ~PriorityPool runs every submitted task to the end
    EXPECT_TRUE(idle_ran);
    EXPECT_LE(
        turns.load(),
        2 * static_cast<int>(PriorityAlgorithm::idle_pick_interval));
}

// Pairs of tasks on a pool pass a token back and forth, so most wakes come
// from another pool thread, racing the threads that move earlier wakes into
// the queue. Meant to be run under ThreadSanitizer as well.
TEST(PriorityAlgorithm, remote_wakes_race_pops)
{
    constexpr unsigned pairs = 16;
    constexpr int rounds = 1000;

    struct Channels
    {
        boost::fibers::buffered_channel<int> ping{2};
        boost::fibers::buffered_channel<int> pong{2};
    };

    std::vector<std::unique_ptr<Channels>> channels;
    channels.reserve(pairs);
    for (unsigned i = 0; i < pairs; ++i) {
        channels.push_back(std::make_unique<Channels>());
    }
    std::atomic<int> mismatches{0};
    {
        // one fiber per task, since each task waits for its partner
        monad::fiber::PriorityPool pool{4, 2 * pairs};
        for (auto const &ch : channels) {
            pool.submit(0, [&c = *ch] {
                for (int r = 0; r < rounds; ++r) {
                    int token = -1;
                    c.ping.pop(token);
                    c.pong.push(token);
                }
            });
            pool.submit(0, [&c = *ch, &mismatches] {
                for (int r = 0; r < rounds; ++r) {
                    c.ping.push(r);
                    int token = -1;
                    c.pong.pop(token);
                    if (token != r) {
                        ++mismatches;
                    }
                }
            });
        }
    } // ~PriorityPool runs every submitted task to the end
    EXPECT_EQ(mismatches.load(), 0);
}
