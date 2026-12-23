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

#include <category/async/config.hpp>
#include <category/async/util.hpp>
#include <category/core/assert.h>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/mpt/db.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/statesync/statesync_messages.h>
#include <category/statesync/statesync_server_network.hpp>
#include <category/statesync/statesync_thread.hpp>

#include <gtest/gtest.h>

#include <boost/scope_exit.hpp>

#include <array>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <future>
#include <memory>
#include <optional>
#include <poll.h>
#include <string>
#include <string_view>
#include <sys/eventfd.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <thread>
#include <unistd.h>
#include <vector>

namespace
{
    // Returns a socket path unique per process to avoid bind() collisions when
    // tests run in parallel. Assumes TMPDIR is short enough that the full path
    // stays within sun_path (108 bytes).
    std::filesystem::path unique_socket_path(std::string_view const name)
    {
        return std::filesystem::temp_directory_path() /
               (std::string(name) + "_" + std::to_string(::getpid()) + ".sock");
    }

    // RAII wrapper for a temporary DB file with no persistent directory entry
    // (accessed via /proc/self/fd/<n>, auto-deleted when fd is closed).
    // The constructor also initializes the on-disk DB format so the file is
    // ready for subsequent Db opens.
    struct TempDb
    {
        int fd;
        std::string path;

        TempDb()
            : fd{MONAD_ASYNC_NAMESPACE::make_temporary_inode()}
            , path{"/proc/self/fd/" + std::to_string(fd)}
        {
            MONAD_ASSERT(fd != -1);
            MONAD_ASSERT(
                -1 !=
                ::ftruncate(fd, static_cast<off_t>(8ULL * 1024 * 1024 * 1024)));
            // Initialize the on-disk DB format; the Db object is not needed
            // after this point.
            (void)monad::mpt::Db{
                std::make_unique<monad::MonadOnDiskMachine>(),
                monad::mpt::OnDiskDbConfig{
                    .append = false, .dbname_path = path}};
        }

        TempDb(TempDb const &) = delete;
        TempDb &operator=(TempDb const &) = delete;

        ~TempDb()
        {
            ::close(fd);
        }
    };

    int listen_on(std::filesystem::path const &socket_path)
    {
        int const fd = socket(AF_UNIX, SOCK_STREAM, 0);
        MONAD_ASSERT(fd >= 0);
        struct sockaddr_un addr;
        memset(&addr, 0, sizeof(addr));
        addr.sun_family = AF_UNIX;
        // Truncation would bind a different path, so fail loudly instead.
        MONAD_ASSERT(socket_path.native().size() < sizeof(addr.sun_path));
        strncpy(addr.sun_path, socket_path.c_str(), sizeof(addr.sun_path) - 1);
        MONAD_ASSERT(bind(fd, (struct sockaddr *)&addr, sizeof(addr)) == 0);
        MONAD_ASSERT(listen(fd, 1) == 0);
        return fd;
    }
}

// The production send path is what statesync_thread.cpp wires in; the other
// statesync tests substitute their own. An upsert type it does not accept
// aborts the serving process, in release builds too.
TEST(StateSyncServerNetwork, send_upsert_accepts_every_upsert_type)
{
    std::filesystem::path const socket_path =
        unique_socket_path("test_statesync_send_upsert");
    std::filesystem::remove(socket_path);
    BOOST_SCOPE_EXIT(&socket_path)
    {
        std::filesystem::remove(socket_path);
    }
    BOOST_SCOPE_EXIT_END

    int const listen_fd = listen_on(socket_path);
    BOOST_SCOPE_EXIT(&listen_fd)
    {
        close(listen_fd);
    }
    BOOST_SCOPE_EXIT_END

    monad_statesync_server_network net{socket_path.c_str()};

    constexpr std::array types{
        SYNC_TYPE_UPSERT_CODE,
        SYNC_TYPE_UPSERT_ACCOUNT,
        SYNC_TYPE_UPSERT_STORAGE,
        SYNC_TYPE_UPSERT_ACCOUNT_DELETE,
        SYNC_TYPE_UPSERT_STORAGE_DELETE,
        SYNC_TYPE_UPSERT_HEADER,
        SYNC_TYPE_UPSERT_STORAGE_PAGE};
    for (auto const type : types) {
        monad::statesync_server_send_upsert(&net, type, nullptr, 0, nullptr, 0);
    }

    // One type byte plus a uint64 length per record, all still buffered:
    // nothing reaches SEND_BATCH_SIZE.
    EXPECT_EQ(net.obuf.size(), types.size() * (1 + sizeof(uint64_t)));
}

TEST(StateSyncServerNetwork, blocked_send_returns_on_shutdown)
{
    std::filesystem::path const socket_path =
        unique_socket_path("test_statesync_blocked_send");
    std::filesystem::remove(socket_path);
    BOOST_SCOPE_EXIT(&socket_path)
    {
        std::filesystem::remove(socket_path);
    }
    BOOST_SCOPE_EXIT_END

    int const listen_fd = listen_on(socket_path);
    BOOST_SCOPE_EXIT(&listen_fd)
    {
        close(listen_fd);
    }
    BOOST_SCOPE_EXIT_END

    std::optional<monad_statesync_server_network> net;
    std::thread connect_thread([&]() { net.emplace(socket_path.c_str()); });
    int const client_fd = accept(listen_fd, nullptr, nullptr);
    connect_thread.join();
    ASSERT_GE(client_fd, 0);
    BOOST_SCOPE_EXIT(&client_fd)
    {
        close(client_fd);
    }
    BOOST_SCOPE_EXIT_END

    // The peer never reads, and this is far more than the socket buffers.
    auto const sender = std::async(std::launch::async, [&net] {
        std::vector<unsigned char> const value(1 << 20, 0xab);
        for (int i = 0; i < 64; ++i) {
            monad::statesync_server_send_upsert(
                &*net,
                SYNC_TYPE_UPSERT_CODE,
                nullptr,
                0,
                value.data(),
                value.size());
        }
    });
    EXPECT_EQ(
        sender.wait_for(std::chrono::milliseconds(200)),
        std::future_status::timeout);

    net->signal_shutdown();
    if (sender.wait_for(std::chrono::seconds(10)) !=
        std::future_status::ready) {
        ADD_FAILURE() << "send still blocked after shutdown";
        ::shutdown(client_fd, SHUT_RDWR);
    }

    // The abandoned send left a partial frame, so the server must close the
    // connection rather than send anything after it.
    std::vector<unsigned char> drained(1 << 16);
    while (true) {
        pollfd pfd{.fd = client_fd, .events = POLLIN, .revents = 0};
        ASSERT_EQ(poll(&pfd, 1, 5000), 1)
            << "connection left open after an abandoned send";
        ssize_t const n = recv(client_fd, drained.data(), drained.size(), 0);
        ASSERT_GE(n, 0);
        if (n == 0) {
            break;
        }
    }
}

TEST(StateSyncServerNetwork, send_to_closed_peer_does_not_raise_sigpipe)
{
    std::filesystem::path const socket_path =
        unique_socket_path("test_statesync_closed_peer");
    std::filesystem::remove(socket_path);
    BOOST_SCOPE_EXIT(&socket_path)
    {
        std::filesystem::remove(socket_path);
    }
    BOOST_SCOPE_EXIT_END

    int const listen_fd = listen_on(socket_path);
    BOOST_SCOPE_EXIT(&listen_fd)
    {
        close(listen_fd);
    }
    BOOST_SCOPE_EXIT_END

    std::optional<monad_statesync_server_network> net;
    std::thread connect_thread([&]() { net.emplace(socket_path.c_str()); });
    int const client_fd = accept(listen_fd, nullptr, nullptr);
    connect_thread.join();
    ASSERT_GE(client_fd, 0);
    close(client_fd);

    monad::statesync_server_send_done(
        &*net, monad_sync_done{.success = true, .prefix = 0, .n = 0});
    EXPECT_TRUE(net->send_failed);
}

// A failed send stops sending only until recv reconnects.
TEST(StateSyncServerNetwork, send_resumes_after_reconnect)
{
    std::filesystem::path const socket_path =
        unique_socket_path("test_statesync_send_resumes");
    std::filesystem::remove(socket_path);
    BOOST_SCOPE_EXIT(&socket_path)
    {
        std::filesystem::remove(socket_path);
    }
    BOOST_SCOPE_EXIT_END

    int const listen_fd = listen_on(socket_path);
    BOOST_SCOPE_EXIT(&listen_fd)
    {
        close(listen_fd);
    }
    BOOST_SCOPE_EXIT_END

    std::optional<monad_statesync_server_network> net;
    std::thread connect_thread([&]() { net.emplace(socket_path.c_str()); });
    int const first_fd = accept(listen_fd, nullptr, nullptr);
    connect_thread.join();
    ASSERT_GE(first_fd, 0);
    close(first_fd);

    monad::statesync_server_send_done(
        &*net, monad_sync_done{.success = true, .prefix = 0, .n = 0});
    ASSERT_TRUE(net->send_failed);

    // The listener is still up, so the reconnect completes without an accept.
    unsigned char type;
    EXPECT_EQ(monad::statesync_server_recv(&*net, &type, 1), -1);
    EXPECT_FALSE(net->send_failed);
    int const second_fd = accept(listen_fd, nullptr, nullptr);
    ASSERT_GE(second_fd, 0);
    BOOST_SCOPE_EXIT(&second_fd)
    {
        close(second_fd);
    }
    BOOST_SCOPE_EXIT_END

    monad::statesync_server_send_done(
        &*net, monad_sync_done{.success = true, .prefix = 3, .n = 4});
    std::array<unsigned char, 1 + sizeof(monad_sync_done)> buf{};
    size_t received = 0;
    while (received < buf.size()) {
        pollfd pfd{.fd = second_fd, .events = POLLIN, .revents = 0};
        ASSERT_EQ(poll(&pfd, 1, 5000), 1) << "nothing sent after reconnecting";
        ssize_t const n =
            recv(second_fd, buf.data() + received, buf.size() - received, 0);
        ASSERT_GT(n, 0);
        received += static_cast<size_t>(n);
    }
    EXPECT_EQ(buf[0], SYNC_TYPE_DONE);
    monad_sync_done done;
    std::memcpy(&done, &buf[1], sizeof(done));
    EXPECT_EQ(done.prefix, 3);
    EXPECT_EQ(done.n, 4);
}

TEST(StateSyncThread, shutdown_via_jthread_stop_token)
{
    // Tests production shutdown: request_stop() → stop_callback →
    // signal_shutdown() → eventfd → poll() wakes → thread exits

    std::filesystem::path const socket_path =
        unique_socket_path("test_statesync_prod");
    std::filesystem::remove(socket_path);
    BOOST_SCOPE_EXIT(&socket_path)
    {
        std::filesystem::remove(socket_path);
    }
    BOOST_SCOPE_EXIT_END

    int const listen_fd = socket(AF_UNIX, SOCK_STREAM, 0);
    ASSERT_GE(listen_fd, 0) << "Failed to create socket: " << strerror(errno);
    BOOST_SCOPE_EXIT(&listen_fd)
    {
        close(listen_fd);
    }
    BOOST_SCOPE_EXIT_END

    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    strncpy(addr.sun_path, socket_path.c_str(), sizeof(addr.sun_path) - 1);

    ASSERT_EQ(bind(listen_fd, (struct sockaddr *)&addr, sizeof(addr)), 0)
        << "Failed to bind socket: " << strerror(errno);
    ASSERT_EQ(listen(listen_fd, 1), 0)
        << "Failed to listen on socket: " << strerror(errno);

    TempDb const db_file;

    monad::mpt::AsyncIOContext io_ctx{
        monad::mpt::ReadOnlyOnDiskDbConfig{.dbname_path = db_file.path}};
    monad::mpt::Db db{io_ctx};
    monad::TrieDb triedb(db);

    std::optional<monad_statesync_server_network> net;
    std::thread connect_thread([&]() { net.emplace(socket_path.c_str()); });

    int const client_fd = accept(listen_fd, nullptr, nullptr);
    ASSERT_GE(client_fd, 0)
        << "Failed to accept connection: " << strerror(errno);
    BOOST_SCOPE_EXIT(&client_fd)
    {
        if (client_fd >= 0) {
            close(client_fd);
        }
    }
    BOOST_SCOPE_EXIT_END

    connect_thread.join();

    std::unique_ptr<monad::StateSyncServer> sync_server =
        monad::make_statesync_server(monad::StateSyncServerConfig{
            .triedb = &triedb,
            .network = &*net,
            .ro_sq_thread_cpu = std::nullopt,
            .dbname_path = db_file.path});

    std::this_thread::sleep_for(std::chrono::milliseconds(50));

    sync_server->thread.request_stop();
    sync_server->thread.join();
}

TEST(StateSyncThread, shutdown_during_reconnect)
{
    // Tests shutdown works when connect() is stuck in retry loop

    std::filesystem::path const socket_path =
        unique_socket_path("test_statesync_reconnect");
    std::filesystem::remove(socket_path);
    BOOST_SCOPE_EXIT(&socket_path)
    {
        std::filesystem::remove(socket_path);
    }
    BOOST_SCOPE_EXIT_END

    int const listen_fd = socket(AF_UNIX, SOCK_STREAM, 0);
    ASSERT_GE(listen_fd, 0) << "Failed to create socket: " << strerror(errno);
    BOOST_SCOPE_EXIT(&listen_fd)
    {
        close(listen_fd);
    }
    BOOST_SCOPE_EXIT_END

    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    strncpy(addr.sun_path, socket_path.c_str(), sizeof(addr.sun_path) - 1);

    ASSERT_EQ(bind(listen_fd, (struct sockaddr *)&addr, sizeof(addr)), 0)
        << "Failed to bind socket: " << strerror(errno);
    ASSERT_EQ(listen(listen_fd, 1), 0)
        << "Failed to listen on socket: " << strerror(errno);

    TempDb const db_file;

    monad::mpt::AsyncIOContext io_ctx{
        monad::mpt::ReadOnlyOnDiskDbConfig{.dbname_path = db_file.path}};
    monad::mpt::Db db{io_ctx};
    monad::TrieDb triedb(db);

    std::optional<monad_statesync_server_network> net;
    std::thread connect_thread([&]() { net.emplace(socket_path.c_str()); });

    int client_fd = accept(listen_fd, nullptr, nullptr);
    ASSERT_GE(client_fd, 0)
        << "Failed to accept connection: " << strerror(errno);
    BOOST_SCOPE_EXIT(&client_fd)
    {
        if (client_fd >= 0) {
            close(client_fd);
        }
    }
    BOOST_SCOPE_EXIT_END

    connect_thread.join();

    std::unique_ptr<monad::StateSyncServer> sync_server =
        monad::make_statesync_server(monad::StateSyncServerConfig{
            .triedb = &triedb,
            .network = &*net,
            .ro_sq_thread_cpu = std::nullopt,
            .dbname_path = db_file.path});

    std::this_thread::sleep_for(std::chrono::milliseconds(50));

    close(client_fd);
    client_fd = -1;
    std::this_thread::sleep_for(std::chrono::milliseconds(100));

    sync_server->thread.request_stop();
    sync_server->thread.join();
}

TEST(StateSyncServerNetworkDeathTest, path_too_long_for_sun_path_aborts)
{
    std::string const path(sizeof(sockaddr_un::sun_path), 'x');
    EXPECT_DEATH(
        (void)monad_statesync_server_network{path.c_str()},
        "statesync socket path is too long");
}
