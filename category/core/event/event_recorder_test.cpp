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

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <latch>
#include <memory>
#include <print>
#include <span>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <limits.h>
#include <linux/limits.h>
#include <pthread.h>
#include <sched.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

#include <category/core/assert.h>
#include <category/core/event/event_def.h>
#include <category/core/event/event_recorder.h>
#include <category/core/event/event_recorder.hpp>
#include <category/core/event/event_ring.h>
#include <category/core/event/event_ring_iter.h>
#include <category/core/event/event_ring_util.h>
#include <category/core/event/test_event_ctypes.h>
#include <category/core/likely.h>

#include <gtest/gtest.h>

static uint8_t PERF_ITER_SHIFT = 20;

// Running the tests with the reader disabled is a good measure of how
// expensive the multithreaded lock-free recording in the writer is, without
// any potential synchronization effects of a reader.
constexpr bool BULK_TEST_ENABLE_READER = true;

constexpr uint8_t DEFAULT_DESCRIPTORS_SHIFT = 20;
constexpr uint8_t DEFAULT_PAYLOAD_BUF_SHIFT = 28;

static void open_event_ring_file(
    char const *const input, uint8_t const descriptors_shift,
    uint8_t const payload_buf_shift, monad_event_ring *const event_ring,
    std::string *const file_path)
{
    int ring_fd;
    char const *error_name;
    int mmap_extra_flags = MAP_POPULATE;

    if (input) {
        // When given an explicit file for an event ring via an environment
        // variable, use that instead of memfd_create
        constexpr mode_t FS_MODE =
            S_IRUSR | S_IWUSR | S_IRGRP | S_IWGRP | S_IROTH;

        // If we have no input specification, use the default value
        *file_path =
            strcmp(input, "") == 0 ? MONAD_EVENT_DEFAULT_TEST_FILE_NAME : input;

        char resolved_path_buf[PATH_MAX];
        int const rc = monad_event_resolve_ring_file(
            MONAD_EVENT_DEFAULT_HUGETLBFS,
            file_path->c_str(),
            resolved_path_buf,
            sizeof resolved_path_buf);
        ASSERT_EQ(rc, 0);
        *file_path = resolved_path_buf;
        error_name = file_path->c_str();

        ring_fd = open(file_path->c_str(), O_RDWR | O_CREAT | O_TRUNC, FS_MODE);
        ASSERT_NE(-1, ring_fd);

        // Use MAP_HUGETLB only if the file is on a filesystem that
        // supports it
        bool fs_supports_hugetlb;
        ASSERT_EQ(
            0,
            monad_check_path_supports_map_hugetlb(
                file_path->c_str(), &fs_supports_hugetlb));
        mmap_extra_flags |= fs_supports_hugetlb ? MAP_HUGETLB : 0;
    }
    else {
        // EVENT_RING_FILE is not defined in the environment;
        // use memfd_create
        constexpr char TEST_MEM_FD_NAME[] = "memfd:event_recorder_test";
        ring_fd = memfd_create(TEST_MEM_FD_NAME, MFD_CLOEXEC | MFD_HUGETLB);
        ASSERT_NE(-1, ring_fd);
        error_name = TEST_MEM_FD_NAME;
        mmap_extra_flags |= MAP_HUGETLB;
    }

    monad_event_ring_simple_config const ring_config = {
        .descriptors_shift = descriptors_shift,
        .payload_buf_shift = payload_buf_shift,
        .context_large_pages = 0,
        .content_type = MONAD_EVENT_CONTENT_TYPE_TEST,
        .schema_hash = &g_monad_test_event_schema_hash};
    ASSERT_EQ(
        0,
        monad_event_ring_init_simple(
            &ring_config,
            MONAD_EVENT_INIT_NO_ZERO_FILL,
            ring_fd,
            0,
            error_name));
    ASSERT_EQ(
        0,
        monad_event_ring_mmap(
            event_ring,
            PROT_READ | PROT_WRITE,
            mmap_extra_flags,
            ring_fd,
            0,
            error_name));
    (void)close(ring_fd);
}

static bool alloc_cpu(cpu_set_t *const avail_cpus, cpu_set_t *const out)
{
    CPU_ZERO(out);
    for (int c = 0; c < CPU_SETSIZE; ++c) {
        if (CPU_ISSET(c, avail_cpus)) {
            CPU_CLR(c, avail_cpus);
            CPU_SET(c, out);
            return true;
        }
    }
    return false;
}

// A writer thread records TEST_COUNTER events as fast as possible, then prints
// its average recording speed (in ns/event). Because of all the atomic
// synchronization in the event ring control structure, writing time increases
// as more concurrent writing threads are used. Accordingly, we divide the
// total number of iterations by the number of writers, so that the test doesn't
// take too long.
static void writer_main(
    monad_event_recorder *const recorder, std::latch *const latch,
    uint8_t const writer_id, uint8_t const writer_thread_count,
    uint32_t const payload_size)
{
    using std::chrono::duration_cast, std::chrono::nanoseconds;
    std::byte local_payload_buf[1 << 14]{};

    uint64_t const writer_iterations =
        (1UL << PERF_ITER_SHIFT) / writer_thread_count;
    MONAD_ASSERT(writer_iterations > 0);
    auto *const test_counter =
        reinterpret_cast<monad_test_event_counter *>(&local_payload_buf[0]);
    test_counter->writer_id = writer_id;
    latch->arrive_and_wait();
    sleep(1);
    auto const start_time = std::chrono::system_clock::now();
    for (uint64_t counter = 0; counter < writer_iterations; ++counter) {
        test_counter->counter = counter;

        uint64_t seqno;
        uint8_t *ring_payload_buf;

        monad_event_descriptor *const event = monad_event_recorder_reserve(
            recorder, payload_size, &seqno, &ring_payload_buf);
        event->event_type = MONAD_TEST_EVENT_COUNTER;
        memcpy(ring_payload_buf, local_payload_buf, payload_size);
        monad_event_recorder_commit(event, seqno);
    }
    auto const end_time = std::chrono::system_clock::now();
    auto const elapsed_nanos = static_cast<uint64_t>(
        duration_cast<nanoseconds>(end_time - start_time).count());
    std::println(
        stdout,
        "writer {} recording speed: {} ns/evt of payload size {} "
        "[{} iterations in {}]",
        writer_id,
        elapsed_nanos / writer_iterations,
        payload_size,
        writer_iterations,
        elapsed_nanos);
}

// The reader thread reads events and does some basic validation of them (e.g.,
// that the sequence numbers are in order, that their payload size is correct,
// etc.)
[[maybe_unused]] static void reader_main(
    monad_event_ring const *const event_ring, std::latch *const latch,
    uint8_t const writer_thread_count, uint32_t const expected_len)
{
    uint64_t const max_writer_iteration =
        (1UL << PERF_ITER_SHIFT) / writer_thread_count;
    alignas(64) monad_event_ring_iter iter;
    std::vector<uint64_t> expected_counters;
    expected_counters.resize(writer_thread_count, 0);
    ASSERT_EQ(0, monad_event_ring_init_iterator(event_ring, &iter));

    latch->arrive_and_wait();
    // Regardless of where the most recent event is, start from 1
    uint64_t cur_seqno = iter.cur_seqno = 1;
    while (cur_seqno <= max_writer_iteration) {
        monad_event_descriptor event;
        monad_event_ring_result const r =
            monad_event_ring_iter_try_next(&iter, &event);
        if (MONAD_UNLIKELY(r == MONAD_EVENT_RING_NOT_READY)) {
            __builtin_ia32_pause();
            continue;
        }
        ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, r);
        EXPECT_EQ(cur_seqno, event.seqno);
        cur_seqno = event.seqno + 1;

        ASSERT_EQ(MONAD_TEST_EVENT_COUNTER, event.event_type);
        ASSERT_EQ(event.payload_size, expected_len);
        auto const test_counter =
            *static_cast<monad_test_event_counter const *>(
                monad_event_ring_payload_peek(event_ring, &event));
        ASSERT_TRUE(monad_event_ring_payload_check(event_ring, &event));
        ASSERT_GT(writer_thread_count, test_counter.writer_id);
        EXPECT_EQ(
            expected_counters[test_counter.writer_id], test_counter.counter);
        expected_counters[test_counter.writer_id] = test_counter.counter + 1;
    }
}

class EventRecorderDefaultFixture : public testing::Test
{
protected:
    void SetUp() override
    {
        open_event_ring_file(
            std::getenv("EVENT_RING_FILE"),
            DEFAULT_DESCRIPTORS_SHIFT,
            DEFAULT_PAYLOAD_BUF_SHIFT,
            &event_ring_,
            &fs_path_);
    }

    void TearDown() override
    {
        monad_event_ring_unmap(&event_ring_);
        if (!empty(fs_path_)) {
            (void)unlink(fs_path_.c_str());
            fs_path_.clear();
        }
    }

    alignas(64) monad_event_ring event_ring_ = {};
    std::string fs_path_;
};

class EventRecorderMultithreadedParametric
    : public EventRecorderDefaultFixture
    , public testing::WithParamInterface<std::tuple<uint8_t, uint32_t>>
{
};

// This is the primary correctness test of the event reader and writer: it is
// multithreaded and therefore checks that the lock-free atomic synchronization
// is working appropriately. The test is parametric in the number of threads
// and the payload size, although only one combination is run automatically in
// the CI. When manually compiled with the macro `RUN_FULL_EVENT_RECORDER_TEST`
// defined, it will run with a variety of writer thread and payload size
// parameters, see the comment below.
TEST_P(EventRecorderMultithreadedParametric, ReadWriteBasic)
{
    auto const [writer_thread_count, payload_size] = GetParam();
    std::latch sync_latch{
        writer_thread_count + (BULK_TEST_ENABLE_READER ? 2 : 1)};
    std::vector<std::thread> writer_threads;
    cpu_set_t avail_cpus;
    cpu_set_t thr_cpu;

    ASSERT_EQ(
        0,
        pthread_getaffinity_np(pthread_self(), sizeof avail_cpus, &avail_cpus));

    // The writers and the reader are each pinned to their own CPU.
    int const needed_cpus =
        writer_thread_count + (BULK_TEST_ENABLE_READER ? 1 : 0);
    if (CPU_COUNT(&avail_cpus) < needed_cpus) {
        GTEST_SKIP() << "needs " << needed_cpus << " usable CPUs, have "
                     << CPU_COUNT(&avail_cpus);
    }

    // The current recorder implementation is multi-threaded so we only need
    // one of these, to be shared with all writer threads
    alignas(64) monad_event_recorder recorder;
    ASSERT_EQ(0, monad_event_ring_init_recorder(&event_ring_, &recorder));
    for (uint8_t t = 0; t < writer_thread_count; ++t) {
        char name[16];
        *std::format_to(name, "writer-{}", t) = '\0';
        ASSERT_TRUE(alloc_cpu(&avail_cpus, &thr_cpu));
        auto &thread = writer_threads.emplace_back(
            writer_main,
            &recorder,
            &sync_latch,
            t,
            writer_thread_count,
            payload_size);
        auto const thr = thread.native_handle();
        pthread_setname_np(thr, name);
        ASSERT_EQ(0, pthread_setaffinity_np(thr, sizeof thr_cpu, &thr_cpu));
    }
    std::thread reader_thread;

    if constexpr (BULK_TEST_ENABLE_READER) {
        ASSERT_TRUE(alloc_cpu(&avail_cpus, &thr_cpu));
        reader_thread = std::thread{
            reader_main,
            &event_ring_,
            &sync_latch,
            writer_thread_count,
            payload_size};
        auto const thr = reader_thread.native_handle();
        pthread_setname_np(thr, "reader");
        ASSERT_EQ(0, pthread_setaffinity_np(thr, sizeof thr_cpu, &thr_cpu));
    }
    sync_latch.arrive_and_wait();
    for (auto &thr : writer_threads) {
        thr.join();
    }
    if (reader_thread.joinable()) {
        reader_thread.join();
    }
}

// Running the full test every time is too slow so we usually leave the
// `RUN_FULL_EVENT_RECORDER_TEST` macro undefined. If you manually define this
// to 1 (and ideally increase PERF_ITER_SHIFT so that it's less noisy) you
// will get recorder performance micro-benchmarks for different combinations
// of concurrent threads and payload sizes.

#if RUN_FULL_EVENT_RECORDER_TEST
INSTANTIATE_TEST_SUITE_P(
    basic_read_write_test, EventRecorderMultithreadedParametric,
    testing::Combine(
        testing::Values(1, 2, 4),
        testing::Values(16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192)));
#else
INSTANTIATE_TEST_SUITE_P(
    basic_read_write_test, EventRecorderMultithreadedParametric,
    testing::Combine(testing::Values(4), testing::Values(128)));
#endif

class EventRecorderPayloadBufShiftParametric
    : public EventRecorderDefaultFixture
    , public testing::WithParamInterface<uint8_t>
{
protected:
    void SetUp() override
    {
        open_event_ring_file(
            "/tmp/event_ring_test_file",
            DEFAULT_DESCRIPTORS_SHIFT,
            GetParam(),
            &event_ring_,
            &fs_path_);
    }
};

// This test checks that exceeding the maximum payload size returns sentinel
// values during the `monad_event_recorder_reserve` step
TEST_P(EventRecorderPayloadBufShiftParametric, PayloadOverflowTest)
{
    alignas(64) monad_event_recorder recorder;
    monad_event_descriptor *event;
    uint64_t seqno;
    uint8_t *payload_buf;

    ASSERT_EQ(0, monad_event_ring_init_recorder(&event_ring_, &recorder));

    constexpr size_t PayloadSizes[] = {
        1UL << 20,
        1UL << 27,
        (1UL << 28) - 2 * MONAD_EVENT_WINDOW_INCR,
        (1UL << 28) - MONAD_EVENT_WINDOW_INCR,
        1UL << 28,
        UINT32_MAX,
        1UL << 32,
        1UL << 33};
    for (size_t const payload_size : PayloadSizes) {
        event = monad_event_recorder_reserve(
            &recorder, payload_size, &seqno, &payload_buf);
        if (payload_size > INT32_MAX) {
            ASSERT_EQ(event, nullptr);
            ASSERT_EQ(seqno, 0);
            ASSERT_EQ(payload_buf, nullptr);
            continue;
        }

        ASSERT_NE(event, nullptr);
        ASSERT_NE(seqno, 0);
        ASSERT_NE(payload_buf, nullptr);
        monad_event_recorder_commit(event, seqno);

        // In the case where we allocated more than the buffer can actually
        // hold, the payload will be expired immediately
        bool const should_be_expired =
            payload_size > ((1UL << GetParam()) - 2 * MONAD_EVENT_WINDOW_INCR);
        ASSERT_EQ(
            should_be_expired,
            !monad_event_ring_payload_check(&event_ring_, event));
    }
}

#if RUN_FULL_PAYLOAD_TEST
INSTANTIATE_TEST_SUITE_P(
    payload_overflow_test, EventRecorderPayloadBufShiftParametric,
    testing::Values(28, 31, 32, 33));
#else
INSTANTIATE_TEST_SUITE_P(
    payload_overflow_test, EventRecorderPayloadBufShiftParametric,
    testing::Values(28));
#endif

// The main test of iterator correctness is the "ReadWriteBasic" parametric
// test, because anything wrong with the multi-threaded reader/writer model is
// likely to be a tricky synchronization issue that would only show up in real
// multi-threaded code. That test only calls `monad_event_ring_iter_try_next`
// though, so this one checks the more niche operations such as the backward
// scanning `monad_event_ring_iter_try_prev` but in a single-threaded manner.
TEST_F(EventRecorderDefaultFixture, BasicIterOps)
{
    alignas(64) monad_event_recorder recorder;
    alignas(64) monad_event_ring_iter event_iter;
    monad_event_descriptor event;
    monad_event_descriptor *ring_event;
    monad_event_ring_result iter_result;
    uint64_t seqno;
    uint8_t *payload_buf;

    ASSERT_EQ(0, monad_event_ring_init_recorder(&event_ring_, &recorder));
    ASSERT_EQ(0, monad_event_ring_init_iterator(&event_ring_, &event_iter));

    // An initialized iterator to an empty ring cannot be copied from
    iter_result = monad_event_ring_iter_try_copy(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_NOT_READY, iter_result);

    for (size_t i = 0; i < 2; ++i) {
        ring_event =
            monad_event_recorder_reserve(&recorder, 0, &seqno, &payload_buf);
        ASSERT_NE(nullptr, ring_event);
        ring_event->event_type = MONAD_TEST_EVENT_COUNTER;
        monad_event_recorder_commit(ring_event, seqno);
    }

    // Copy descriptor #1 and advance
    iter_result = monad_event_ring_iter_try_next(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(1, event.seqno);

    // Copy descriptor #2 and advance
    iter_result = monad_event_ring_iter_try_next(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(2, event.seqno);

    // Descriptor #3 isn't ready
    iter_result = monad_event_ring_iter_try_next(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_NOT_READY, iter_result);

    // Iterator is pointing at the (as yet unmaterialized) descriptor #3 slot;
    // move backwards first, and copy descriptor #2 out, i.e., `*--i`
    iter_result = monad_event_ring_iter_try_prev(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(2, event.seqno);

    // Prove we really did the `--i` part of `*--i` and not `*(i - 1)`
    iter_result = monad_event_ring_iter_try_copy(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(2, event.seqno);

    // Move backward again, copy descriptor #1 out
    iter_result = monad_event_ring_iter_try_prev(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(1, event.seqno);

    // Iterator is pointing at the first event and can't move backwards
    iter_result = monad_event_ring_iter_try_prev(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_NOT_READY, iter_result);

    // Move back to seqno 2 and manually copy it
    monad_event_ring_iter_set_seqno(&event_iter, 2);
    iter_result = monad_event_ring_iter_try_copy(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(2, event.seqno);

    // Advancing by -1 moves back seqno 1
    ASSERT_EQ(1, monad_event_ring_iter_advance(&event_iter, -1));
    iter_result = monad_event_ring_iter_try_copy(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(1, event.seqno);

    // Cannot move backward past 1
    ASSERT_EQ(1, monad_event_ring_iter_advance(&event_iter, -1));
    iter_result = monad_event_ring_iter_try_copy(&event_iter, &event);
    ASSERT_EQ(MONAD_EVENT_RING_SUCCESS, iter_result);
    ASSERT_EQ(1, event.seqno);
}

// This test checks that payloads larger than WINDOW_INCR are recorded without
// error
TEST_F(EventRecorderDefaultFixture, LargePayloads)
{
    alignas(64) monad_event_recorder recorder;
    alignas(64) monad_event_ring_iter iter;
    monad_event_descriptor *event;
    monad_event_descriptor first_event;
    monad_event_descriptor second_event;
    uint64_t seqno;
    uint8_t *payload_buf;

    ASSERT_EQ(0, monad_event_ring_init_recorder(&event_ring_, &recorder));
    ASSERT_EQ(0, monad_event_ring_init_iterator(&event_ring_, &iter));

    // Make a large buffer, 4 times larger than WINDOW_INCR
    auto const big_buffer =
        std::make_unique<uint32_t[]>(MONAD_EVENT_WINDOW_INCR);
    auto const big_buffer_bytes =
        std::as_bytes(std::span{big_buffer.get(), MONAD_EVENT_WINDOW_INCR});
    for (uint32_t i = 0; i < MONAD_EVENT_WINDOW_INCR; ++i) {
        big_buffer[i] = i;
    }

    // Wrap around once
    for (uint64_t i = 0;
         i < (1UL << DEFAULT_PAYLOAD_BUF_SHIFT) / MONAD_EVENT_WINDOW_INCR;
         ++i) {
        event = monad_event_recorder_reserve(
            &recorder, size(big_buffer_bytes), &seqno, &payload_buf);
        ASSERT_NE(event, nullptr);
        // We don't actually need to memcpy here, we're just trying to fill up
        // the ring; it's better that we _don't_ copy, so that buffer contents
        // remain zero and our memcmp(3) check will catch errors
        monad_event_recorder_commit(event, seqno);
        ASSERT_EQ(
            MONAD_EVENT_RING_SUCCESS,
            monad_event_ring_iter_try_next(&iter, &first_event));
    }

    for (monad_event_descriptor *output : {&first_event, &second_event}) {
        event = monad_event_recorder_reserve(
            &recorder, size(big_buffer_bytes), &seqno, &payload_buf);
        ASSERT_NE(event, nullptr);
        memcpy(payload_buf, data(big_buffer_bytes), size(big_buffer_bytes));
        monad_event_recorder_commit(event, seqno);
        ASSERT_EQ(
            MONAD_EVENT_RING_SUCCESS,
            monad_event_ring_iter_try_next(&iter, output));
    }

    ASSERT_TRUE(monad_event_ring_payload_check(&event_ring_, &first_event));
    ASSERT_TRUE(monad_event_ring_payload_check(&event_ring_, &second_event));

    ASSERT_EQ(
        0,
        memcmp(
            monad_event_ring_payload_peek(&event_ring_, &first_event),
            data(big_buffer_bytes),
            size(big_buffer_bytes)));
    ASSERT_EQ(
        0,
        memcmp(
            monad_event_ring_payload_peek(&event_ring_, &second_event),
            data(big_buffer_bytes),
            size(big_buffer_bytes)));
}

TEST_F(EventRecorderDefaultFixture, CxxInterface)
{
    using namespace monad;

    constexpr unsigned VLT_ARRAY_1[] = {12345678U, 87654321U, 0xBEEFCAFE};
    constexpr char VLT_ARRAY_2[] = "Hello world!";
    constexpr uint64_t CONTENT_EXT_0 = 0x7F56938801020304UL;

    auto ex_recorder = EventRecorder::from_event_ring(&event_ring_);
    ASSERT_TRUE(ex_recorder);
    EventRecorder recorder = std::move(*ex_recorder);

    // Note: the subspan(0) calls are there to make the spans into dynamic
    // extent spans, rather than compile-time fixed-sized spans. Normally this
    // API is never given fixed-sized spans, because the trailing buffer
    // variadic args are by definition used for recording variably-sized
    // trailing data. `std::span{x}` evaluates to a fixed-sized span because
    // our testing data has a compile-time-known extent.
    ReservedEvent const vlt_event =
        recorder.reserve_event<monad_test_event_vlt>(
            MONAD_TEST_EVENT_VLT,
            as_bytes(std::span{VLT_ARRAY_1}).subspan(0),
            std::span<std::byte const>{},
            as_bytes(std::span{VLT_ARRAY_2}).subspan(0));
    ASSERT_NE(vlt_event.event, nullptr);
    ASSERT_NE(vlt_event.payload, nullptr);
    ASSERT_NE(vlt_event.seqno, 0);

    *vlt_event.payload = monad_test_event_vlt{
        .vlt_1_length = static_cast<uint32_t>(std::size(VLT_ARRAY_1)),
        .vlt_2_length = static_cast<uint32_t>(std::size(VLT_ARRAY_2))};
    vlt_event.event->content_ext[0] = CONTENT_EXT_0;
    recorder.commit(vlt_event);

    monad_event_descriptor event;
    ASSERT_EQ(
        monad_event_ring_try_copy(&event_ring_, vlt_event.seqno, &event),
        MONAD_EVENT_RING_SUCCESS);
    ASSERT_EQ(event.event_type, MONAD_TEST_EVENT_VLT);
    ASSERT_EQ(event.content_ext[0], CONTENT_EXT_0);

    auto const *const vlt_payload = static_cast<monad_test_event_vlt const *>(
        monad_event_ring_payload_peek(&event_ring_, &event));
    ASSERT_EQ(memcmp(vlt_payload + 1, VLT_ARRAY_1, sizeof VLT_ARRAY_1), 0);
    ASSERT_EQ(
        memcmp(
            reinterpret_cast<std::byte const *>(vlt_payload + 1) +
                sizeof VLT_ARRAY_1,
            VLT_ARRAY_2,
            sizeof VLT_ARRAY_2),
        0);
}

TEST_F(EventRecorderDefaultFixture, CxxOverflowError)
{
    using namespace monad;
    std::vector<uint8_t> truncated;

    // Make some data to put in the truncated buffer region. We will also pass
    // in a giant buffer after this one, to cause the > 4GiB overflow. The
    // giant buffer may not point to valid memory, but because we will have
    // copied up the maximum truncation size from this smaller buffer first,
    // the library won't try to access the giant buffer
    truncated.resize(EventRecorder::RECORD_ERROR_TRUNCATED_SIZE);
    for (unsigned i = 0; i < EventRecorder::RECORD_ERROR_TRUNCATED_SIZE; ++i) {
        truncated[i] = static_cast<uint8_t>(i);
    }

    auto ex_recorder = EventRecorder::from_event_ring(&event_ring_);
    ASSERT_TRUE(ex_recorder);
    EventRecorder recorder = std::move(*ex_recorder);

    constexpr size_t OverflowSize = 1UL << 32;
    ReservedEvent const vlt_event =
        recorder.reserve_event<monad_test_event_vlt>(
            MONAD_TEST_EVENT_VLT,
            std::span<std::byte const>{},
            std::as_bytes(std::span{truncated}),
            std::span{
                reinterpret_cast<std::byte const *>(truncated.data()),
                OverflowSize});
    ASSERT_NE(vlt_event.event, nullptr);
    ASSERT_NE(vlt_event.payload, nullptr);
    ASSERT_NE(vlt_event.seqno, 0);

    // The user will typically not know that error has happened; they will
    // write into the payload area as though this is the real payload, but
    // it's really part of the MONAD_EVENT_RECORD_ERROR layout
    *vlt_event.payload =
        monad_test_event_vlt{.vlt_1_length = 0, .vlt_2_length = 0};

    recorder.commit(vlt_event);

    monad_event_descriptor event;
    ASSERT_EQ(
        monad_event_ring_try_copy(&event_ring_, vlt_event.seqno, &event),
        MONAD_EVENT_RING_SUCCESS);
    ASSERT_EQ(event.event_type, MONAD_EVENT_RECORD_ERROR_EVENT_TYPE);

    size_t const expected_requested_payload_size =
        sizeof(*vlt_event.payload) + std::size(truncated) + OverflowSize;
    auto const *const written_error =
        static_cast<monad_event_record_error const *>(
            monad_event_ring_payload_peek(&event_ring_, &event));

    size_t const expected_truncation_size =
        EventRecorder::RECORD_ERROR_TRUNCATED_SIZE - sizeof(*written_error);
    ASSERT_EQ(written_error->error_type, MONAD_EVENT_RECORD_ERROR_OVERFLOW_4GB);
    ASSERT_EQ(written_error->dropped_event_type, MONAD_TEST_EVENT_VLT);
    ASSERT_EQ(written_error->truncated_payload_size, expected_truncation_size);
    ASSERT_EQ(
        written_error->requested_payload_size, expected_requested_payload_size);

    // `*vlt_event.payload` is still copied into the error event, into the
    // truncation area
    ASSERT_EQ(
        memcmp(
            written_error + 1, vlt_event.payload, sizeof(*vlt_event.payload)),
        0);

    // Part of the VLT (as much as will fit) is also copied
    size_t const vlt_offset =
        sizeof(*written_error) + sizeof(*vlt_event.payload);
    ASSERT_EQ(
        memcmp(
            reinterpret_cast<std::byte const *>(written_error) + vlt_offset,
            std::data(truncated),
            written_error->truncated_payload_size - sizeof(*vlt_event.payload)),
        0);
}
