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

#include <category/core/io/config.hpp>

#include <liburing.h>

#include <cstdint>
#include <expected>
#include <optional>
#include <string_view>

MONAD_IO_NAMESPACE_BEGIN

//! CPU time the kernel reports for a ring's SQPOLL thread in its fdinfo. A
//! kernel without upstream 8ac9b0d33e5c counts the system time of the whole
//! process in both, not only that thread's.
struct SqPollTimes
{
    uint64_t total_ns;
    uint64_t work_ns; //!< The part spent in loop iterations that found work
};

enum class SqPollTimesUnavailable
{
    no_sqpoll,
    unreadable,
    unsupported, //!< The kernel predates the times or prints them differently
    //! The read lost the SQPOLL thread's lock, or the thread was exiting
    contended,
};

std::expected<SqPollTimes, SqPollTimesUnavailable>
parse_sqpoll_times(std::string_view fdinfo) noexcept;

struct RingConfig
{
    unsigned entries{128}; //!< Number of submission queue entries
    //! If set, turn on kernel polling of submission ring on the specified CPU
    std::optional<unsigned> sq_thread_cpu{};
    //! Number of completion queue entries; 0 leaves the kernel default of
    //! twice the submission queue. Must cover every operation that can be in
    //! flight at once, as the kernel may drop completions that do not fit.
    unsigned cq_entries{0};

    RingConfig() = default;

    constexpr explicit RingConfig(unsigned const entries_)
        : entries(entries_)
    {
    }

    constexpr RingConfig(
        unsigned const entries_, std::optional<unsigned> const sq_thread_cpu_)
        : entries(entries_)
        , sq_thread_cpu(sq_thread_cpu_)
    {
    }
};

class Ring final
{
    io_uring ring_;
    io_uring_params const params_;

public:
    explicit Ring(RingConfig const &config = {});
    ~Ring();

    Ring(Ring const &) = delete;
    Ring(Ring &&) = delete;
    Ring &operator=(Ring const &) = delete;
    Ring &operator=(Ring &&) = delete;

    [[gnu::always_inline]] io_uring const &get_ring() const
    {
        return ring_;
    }

    [[gnu::always_inline]] io_uring &get_ring()
    {
        return ring_;
    }

    [[gnu::always_inline]] io_uring_params const &get_params() const
    {
        return params_;
    }

    [[gnu::always_inline]] unsigned get_sq_entries() const
    {
        return params_.sq_entries;
    }

    [[gnu::always_inline]] unsigned get_cq_entries() const
    {
        return params_.cq_entries;
    }

    [[gnu::always_inline]] bool must_call_uring_submit() const
    {
        return !(params_.flags & IORING_SETUP_SQPOLL);
    }

    std::expected<SqPollTimes, SqPollTimesUnavailable> sqpoll_times() const;
};

static_assert(sizeof(Ring) == 336);
static_assert(alignof(Ring) == 8);

MONAD_IO_NAMESPACE_END
