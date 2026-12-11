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
#include <category/core/byte_string.hpp>
#include <category/core/config.hpp>
#include <category/core/log.hpp>
#include <category/statesync/statesync_messages.h>

#include <quill/bundled/fmt/ranges.h>
#include <quill/std/Chrono.h>

#include <array>
#include <chrono>
#include <poll.h>
#include <sys/eventfd.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <thread>
#include <type_traits>
#include <utility>

struct monad_statesync_server_network
{
    int fd;
    int shutdown_eventfd;
    monad::byte_string obuf;
    std::string path;

    void connect()
    {
        MONAD_ASSERT_PRINTF(
            path.size() < sizeof(sockaddr_un::sun_path),
            "statesync socket path is too long (%zu bytes, max %zu): %s",
            path.size(),
            sizeof(sockaddr_un::sun_path) - 1,
            path.c_str());
        fd = socket(AF_UNIX, SOCK_STREAM, 0);
        MONAD_ASSERT_PRINTF(
            fd >= 0, "failed to create socket: %s", strerror(errno));
        struct sockaddr_un addr;
        memset(&addr, 0, sizeof(addr));
        addr.sun_family = AF_UNIX;
        strncpy(addr.sun_path, path.c_str(), sizeof(addr.sun_path) - 1);

        while (::connect(fd, (sockaddr *)&addr, sizeof(addr)) != 0) {
            // Check if shutdown was requested before sleeping
            std::array<pollfd, 1> pfds{};
            pfds[0].fd = shutdown_eventfd;
            pfds[0].events = POLLIN;

            // Poll with short timeout to check for shutdown signal
            int const poll_ret = poll(pfds.data(), pfds.size(), 1);

            if (poll_ret > 0 && (pfds[0].revents & POLLIN)) {
                // Shutdown requested, abort connection attempt
                LOG_WARNING("Connect aborted due to shutdown request");
                return;
            }
        }
    }

    void signal_shutdown()
    {
        uint64_t const val = 1;
        ssize_t const res = write(shutdown_eventfd, &val, sizeof(val));
        if (res != sizeof(val)) {
            LOG_WARNING(
                "Failed to signal shutdown eventfd: {}", strerror(errno));
        }
    }

    explicit monad_statesync_server_network(char const *const path)
        : path{path}
    {
        shutdown_eventfd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
        MONAD_ASSERT_PRINTF(
            shutdown_eventfd >= 0,
            "failed to create eventfd: %s",
            strerror(errno));
        connect();
    }

    ~monad_statesync_server_network()
    {
        if (shutdown_eventfd >= 0) {
            close(shutdown_eventfd);
        }
        if (fd >= 0) {
            close(fd);
        }
    }
};

MONAD_NAMESPACE_BEGIN

namespace
{
    constexpr size_t SEND_BATCH_SIZE = 64 * 1024;

    // No `default` label: a new monad_sync_type must be classified here or
    // the build fails, rather than aborting the serving process at runtime.
    constexpr bool is_upsert(monad_sync_type const type)
    {
        switch (type) {
        case SYNC_TYPE_UPSERT_CODE:
        case SYNC_TYPE_UPSERT_ACCOUNT:
        case SYNC_TYPE_UPSERT_STORAGE:
        case SYNC_TYPE_UPSERT_ACCOUNT_DELETE:
        case SYNC_TYPE_UPSERT_STORAGE_DELETE:
        case SYNC_TYPE_UPSERT_HEADER:
        case SYNC_TYPE_UPSERT_STORAGE_PAGE:
            return true;
        case SYNC_TYPE_REQUEST:
        case SYNC_TYPE_TARGET:
        case SYNC_TYPE_DONE:
        case SYNC_TYPE_SEGMENT_REQUEST:
        case SYNC_TYPE_SEGMENT_DONE:
            return false;
        }
        return false;
    }

    void send(int const fd, byte_string_view const buf)
    {
        size_t nsent = 0;
        while (nsent < buf.size()) {
            ssize_t const res =
                ::send(fd, buf.data() + nsent, buf.size() - nsent, 0);
            if (res == -1) {
                if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
                    LOG_ERROR(
                        "send error: {}, fd={}, nsent={}, size={}",
                        strerror(errno),
                        fd,
                        nsent,
                        buf.size());
                    break;
                }
                else {
                    continue;
                }
            }
            nsent += static_cast<size_t>(res);
        }
    }
}

inline ssize_t statesync_server_recv(
    monad_statesync_server_network *const net, unsigned char *const buf,
    size_t const n)
{
    size_t total_received = 0;

    while (total_received < n) {
        std::array<pollfd, 2> pfds{};
        pfds[0].fd = net->fd;
        pfds[0].events = POLLIN;

        pfds[1].fd = net->shutdown_eventfd;
        pfds[1].events = POLLIN;

        int const poll_ret = poll(pfds.data(), pfds.size(), -1);

        if (poll_ret < 0) {
            if (errno == EINTR) {
                continue;
            }
            LOG_ERROR("poll error: {}", strerror(errno));
            return -1;
        }

        if (pfds[1].revents & POLLIN) {
            return -1;
        }

        if (pfds[0].revents & (POLLERR | POLLHUP | POLLNVAL)) {
            LOG_WARNING("socket error event, reconnecting");
            if (close(net->fd) < 0) {
                LOG_ERROR("failed to close socket: {}", strerror(errno));
            }
            net->fd = -1;
            net->connect();
            return -1;
        }

        if (pfds[0].revents & POLLIN) {
            ssize_t const ret = recv(
                net->fd,
                buf + total_received,
                n - total_received,
                MSG_DONTWAIT);

            if (ret == 0 ||
                (ret < 0 && (errno == ECONNRESET || errno == ENOTCONN))) {
                LOG_WARNING("connection closed, reconnecting");
                if (close(net->fd) < 0) {
                    LOG_ERROR("failed to close socket: {}", strerror(errno));
                }
                net->fd = -1;
                net->connect();
                return -1;
            }
            else if (
                ret < 0 &&
                (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
                LOG_ERROR("recv error: {}", strerror(errno));
                return -1;
            }
            else if (ret > 0) {
                total_received += static_cast<size_t>(ret);
            }
        }
    }

    return static_cast<ssize_t>(n);
}

inline void statesync_server_send_upsert(
    monad_statesync_server_network *const net, monad_sync_type const type,
    unsigned char const *const v1, uint64_t const size1,
    unsigned char const *const v2, uint64_t const size2)
{
    MONAD_ASSERT(v1 != nullptr || size1 == 0);
    MONAD_ASSERT(v2 != nullptr || size2 == 0);
    MONAD_ASSERT(is_upsert(type));

    [[maybe_unused]] auto const start = std::chrono::steady_clock::now();
    net->obuf.push_back(type);
    uint64_t const size = size1 + size2;
    net->obuf.append(
        reinterpret_cast<unsigned char const *>(&size), sizeof(size));
    if (v1 != nullptr) {
        net->obuf.append(v1, size1);
    }
    if (v2 != nullptr) {
        net->obuf.append(v2, size2);
    }

    if (net->obuf.size() >= SEND_BATCH_SIZE) {
        send(net->fd, net->obuf);
        net->obuf.clear();
    }

    LOG_DEBUG(
        "sending upsert type={} {} ns={}",
        std::to_underlying(type),
        fmt::format(
            "v1=0x{:02x} v2=0x{:02x}",
            fmt::join(std::as_bytes(std::span(v1, size1)), ""),
            fmt::join(std::as_bytes(std::span(v2, size2)), "")),
        std::chrono::duration_cast<std::chrono::nanoseconds>(
            std::chrono::steady_clock::now() - start));
}

inline void statesync_server_send_done(
    monad_statesync_server_network *const net, monad_sync_done const msg)
{
    [[maybe_unused]] auto const start = std::chrono::steady_clock::now();
    net->obuf.push_back(SYNC_TYPE_DONE);
    net->obuf.append(
        reinterpret_cast<unsigned char const *>(&msg), sizeof(msg));
    send(net->fd, net->obuf);
    net->obuf.clear();
    LOG_DEBUG(
        "sending done success={} prefix={} n={} time={}",
        msg.success,
        msg.prefix,
        msg.n,
        std::chrono::duration_cast<std::chrono::microseconds>(
            std::chrono::steady_clock::now() - start));
}

// Sent verbatim, so it must have no padding bytes.
static_assert(
    std::has_unique_object_representations_v<monad_sync_segment_done>);

inline void statesync_server_send_segment_done(
    monad_statesync_server_network *const net,
    monad_sync_segment_done const msg)
{
    net->obuf.push_back(SYNC_TYPE_SEGMENT_DONE);
    net->obuf.append(
        reinterpret_cast<unsigned char const *>(&msg), sizeof(msg));
    send(net->fd, net->obuf);
    net->obuf.clear();
    LOG_DEBUG("sending segment done status={}", std::to_underlying(msg.status));
}

MONAD_NAMESPACE_END
