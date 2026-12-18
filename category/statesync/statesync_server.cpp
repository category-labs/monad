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

#include <category/async/io.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/config.hpp>
#include <category/core/keccak.hpp>
#include <category/core/likely.h>
#include <category/core/log.hpp>
#include <category/core/runtime/unaligned.hpp>
#include <category/crypto/keccak.h>
#include <category/execution/ethereum/core/rlp/bytes_rlp.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>
#include <category/mpt/node_cursor.hpp>
#include <category/mpt/traverse.hpp>
#include <category/mpt/traverse_ordered.hpp>
#include <category/mpt/util.hpp>
#include <category/statesync/statesync_cursor.hpp>
#include <category/statesync/statesync_messages.h>
#include <category/statesync/statesync_server.h>
#include <category/statesync/statesync_server_context.hpp>
#include <category/statesync/statesync_version.h>

#include <quill/std/Chrono.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/un.h>
#include <utility>

struct monad_statesync_server
{
    monad_statesync_server_context *context;
    monad_statesync_server_network *net;
    ssize_t (*statesync_server_recv)(
        monad_statesync_server_network *, unsigned char *, size_t);
    void (*statesync_server_send_upsert)(
        struct monad_statesync_server_network *, monad_sync_type,
        unsigned char const *v1, uint64_t size1, unsigned char const *v2,
        uint64_t size2);
    void (*statesync_server_send_done)(
        monad_statesync_server_network *, monad_sync_done);
    void (*statesync_server_send_segment_done)(
        monad_statesync_server_network *, monad_sync_segment_done);
};

using namespace monad;
using namespace monad::mpt;

MONAD_ANONYMOUS_NAMESPACE_BEGIN

// The server's own ceilings on a segment; a request may ask for less.
constexpr monad_sync_budget MAX_SEGMENT_BUDGET{
    .bytes = 4 * 1024 * 1024, .upserts = 1 << 16, .work = 1 << 16};

// Reads still in flight when a segment ends are wasted.
constexpr uint64_t MAX_SEGMENT_READS = 4096;

constexpr unsigned HASH_NIBBLES = KECCAK256_SIZE * 2;

struct Upsert
{
    monad_sync_type type;
    byte_string_view v1;
    byte_string_view v2{};
};

void send_upsert(monad_statesync_server &sync, Upsert const &upsert)
{
    sync.statesync_server_send_upsert(
        sync.net,
        upsert.type,
        upsert.v1.data(),
        upsert.v1.size(),
        upsert.v2.data(),
        upsert.v2.size());
}

// validate the request sent by client
bool static_validate_request(monad_sync_request const &rq)
{
    // sanity check the number of bytes in the prefix
    constexpr size_t MAX_PREFIX_BYTES = sizeof(decltype(rq.prefix));
    static_assert(MAX_PREFIX_BYTES == 8);
    if (rq.prefix_bytes > MAX_PREFIX_BYTES) {
        LOG_INFO(
            "Invalid request: prefix_bytes={} exceeds maximum={}",
            rq.prefix_bytes,
            MAX_PREFIX_BYTES);
        return false;
    }

    // validate target
    if (rq.target == INVALID_BLOCK_NUM) {
        LOG_INFO(
            "Invalid request: target cannot be INVALID_BLOCK_NUM ({})",
            INVALID_BLOCK_NUM);
        return false;
    }

    // Validate block number ordering: from <= until <= target
    if (rq.from > rq.until) {
        LOG_INFO("Invalid request: from={} > until={}", rq.from, rq.until);
        return false;
    }

    if (rq.until > rq.target) {
        LOG_INFO("Invalid request: until={} > target={}", rq.until, rq.target);
        return false;
    }

    // Validate old_target == INVALID_BLOCK_NUM || old_target <= target
    if (rq.old_target != INVALID_BLOCK_NUM) {
        if (rq.old_target > rq.target) {
            LOG_INFO(
                "Invalid request: old_target={} > target={}",
                rq.old_target,
                rq.target);
            return false;
        }
    }

    return true;
}

byte_string from_prefix(uint64_t const prefix, size_t const n_bytes)
{
    byte_string bytes;
    for (size_t i = 0; i < n_bytes; ++i) {
        bytes.push_back((prefix >> ((n_bytes - i - 1) * 8)) & 0xff);
    }
    return bytes;
}

// The passes of the first 256 prefixes each send one of the 256 headers
// before the target.
bool sends_header(monad_sync_request const &rq)
{
    return rq.prefix < 256 && rq.target > rq.prefix;
}

std::optional<byte_string> find_header(mpt::Db &db, uint64_t const version)
{
    NodeCursor const root{db.load_root_for_version(version)};
    if (!root.is_valid()) {
        LOG_INFO(
            "Request failed: header root not found for version={}", version);
        return std::nullopt;
    }
    auto const res =
        db.find(root, concat(FINALIZED_NIBBLE, BLOCKHEADER_NIBBLE), version);
    if (res.has_error() || !res.value().is_valid()) {
        LOG_INFO(
            "Request failed: block header not found for version={}", version);
        return std::nullopt;
    }
    auto const &val = res.value().node->value();
    MONAD_ASSERT(!val.empty());
    return byte_string{val};
}

std::optional<NodeCursor>
find_finalized_root(mpt::Db &db, NodeCursor const &root, uint64_t const target)
{
    auto const finalized_root = db.find(root, finalized_nibbles, target);
    if (!finalized_root.has_value()) {
        LOG_INFO(
            "Request failed: finalized root not found for target={}", target);
        return std::nullopt;
    }
    if (db.find(finalized_root.value(), state_nibbles, target).has_error()) {
        LOG_INFO("Request failed: state tree not found for target={}", target);
        return std::nullopt;
    }
    if (db.find(finalized_root.value(), code_nibbles, target).has_error()) {
        LOG_INFO("Request failed: code tree not found for target={}", target);
        return std::nullopt;
    }
    return finalized_root.value();
}

// Calls `f` with the upsert that replays `deletion` at a client, or with
// nullopt when the account hashes outside the pass's prefix.
template <class F>
decltype(auto) with_deletion_upsert(
    Deletion const &deletion, byte_string_view const prefix, F &&f)
{
    auto const &[addr, key] = deletion;
    auto const hash = keccak256(addr.bytes);
    if (!byte_string_view{hash.bytes, sizeof(hash.bytes)}.starts_with(prefix)) {
        return std::forward<F>(f)(std::optional<Upsert>{});
    }
    byte_string_view const addr_bytes{addr.bytes, sizeof(addr.bytes)};
    if (!key.has_value()) {
        return std::forward<F>(f)(std::optional<Upsert>{
            Upsert{.type = SYNC_TYPE_UPSERT_ACCOUNT_DELETE, .v1 = addr_bytes}});
    }
    auto const skey = rlp::encode_bytes32_compact(key.value());
    return std::forward<F>(f)(std::optional<Upsert>{Upsert{
        .type = SYNC_TYPE_UPSERT_STORAGE_DELETE,
        .v1 = addr_bytes,
        .v2 = skey}});
}

bool send_deletion(
    monad_statesync_server *const sync, monad_sync_request const &rq,
    monad_statesync_server_context &ctx, uint64_t *const num_upserts,
    uint64_t *const upsert_bytes)
{
    MONAD_ASSERT(
        rq.old_target <= rq.target || rq.old_target == INVALID_BLOCK_NUM);

    if (rq.old_target == INVALID_BLOCK_NUM) {
        return true;
    }

    auto const prefix = from_prefix(rq.prefix, rq.prefix_bytes);
    auto const fn =
        [sync, num_upserts, upsert_bytes](std::optional<Upsert> const &upsert) {
            if (upsert.has_value()) {
                send_upsert(*sync, upsert.value());
                ++(*num_upserts);
                *upsert_bytes += upsert->v1.size() + upsert->v2.size();
            }
        };

    for (uint64_t i = rq.old_target + 1; i <= rq.target; ++i) {
        auto const deletions = ctx.deletions.find(i);
        if (!deletions) {
            LOG_INFO(
                "Request failed: deletion not found for block={} "
                "(old_target={}, "
                "target={})",
                i,
                rq.old_target,
                rq.target);
            return false;
        }
        for (auto const &deletion : *deletions) {
            with_deletion_upsert(deletion, prefix, fn);
        }
    }
    return true;
}

bool statesync_server_handle_request(
    monad_statesync_server *const sync, monad_sync_request const rq)
{
    uint64_t disk_ios_start = 0;
    uint64_t disk_bytes_start = 0;
    auto const *io = monad::async::AsyncIO::thread_instance();
    if (io != nullptr) {
        disk_ios_start = io->total_reads_submitted();
        disk_bytes_start = io->total_bytes_read();
    }

    uint64_t num_upserts = 0;
    uint64_t upsert_bytes = 0;

    struct Traverse final : public TraverseMachine
    {
        unsigned char nibble;
        unsigned depth;
        Address addr;
        monad_statesync_server *sync;
        NibblesView prefix;
        uint64_t from;
        uint64_t until;
        uint64_t *num_upserts;
        uint64_t *upsert_bytes;
        // peer speaks 1.3 or newer, so storage pages go out verbatim
        bool emit_page_records;

        Traverse(
            monad_statesync_server *const sync, NibblesView const prefix,
            uint64_t const from, uint64_t const until,
            uint64_t *const num_upserts, uint64_t *const upsert_bytes,
            bool const emit_page_records)
            : nibble{INVALID_BRANCH}
            , depth{0}
            , sync{sync}
            , prefix{prefix}
            , from{from}
            , until{until}
            , num_upserts{num_upserts}
            , upsert_bytes{upsert_bytes}
            , emit_page_records{emit_page_records}
        {
        }

        virtual bool down(unsigned char const branch, Node const &node) override
        {
            if (branch == INVALID_BRANCH) {
                MONAD_ASSERT(depth == 0);
                return true;
            }
            else if (depth == 0 && nibble == INVALID_BRANCH) {
                nibble = branch;
                return true;
            }

            MONAD_ASSERT(nibble == STATE_NIBBLE || nibble == CODE_NIBBLE);
            MONAD_ASSERT(
                depth >= prefix.nibble_size() || prefix.get(depth) == branch);
            auto const ext = node.path_nibble_view();
            for (auto i = depth + 1; i < prefix.nibble_size(); ++i) {
                auto const j = i - (depth + 1);
                if (j >= ext.nibble_size()) {
                    break;
                }
                if (ext.get(j) != prefix.get(i)) {
                    return false;
                }
            }

            MONAD_ASSERT(node.version >= 0);
            auto const v = static_cast<uint64_t>(node.version);
            if (v < from) {
                return false;
            }

            depth += 1 + ext.nibble_size();

            bool const account =
                depth == HASH_NIBBLES && nibble == STATE_NIBBLE;
            if (account && node.number_of_children() > 0) {
                MONAD_ASSERT(node.has_value());
                auto raw = node.value();
                auto const res = decode_account_db(raw);
                MONAD_ASSERT(res.has_value());
                addr = std::get<Address>(res.assume_value());
            }

            if (node.has_value() && v <= until) {
                auto const send_upsert = [&](monad_sync_type const type,
                                             unsigned char const *const v1 =
                                                 nullptr,
                                             uint64_t const size1 = 0) {
                    auto const value = node.value();
                    sync->statesync_server_send_upsert(
                        sync->net, type, v1, size1, value.data(), value.size());
                    ++(*num_upserts);
                    *upsert_bytes += size1 + value.size();
                };

                if (nibble == CODE_NIBBLE) {
                    MONAD_ASSERT(depth == HASH_NIBBLES);
                    send_upsert(SYNC_TYPE_UPSERT_CODE);
                }
                else {
                    MONAD_ASSERT(nibble == STATE_NIBBLE);
                    if (depth == HASH_NIBBLES) {
                        send_upsert(SYNC_TYPE_UPSERT_ACCOUNT);
                    }
                    else {
                        MONAD_ASSERT(depth == (HASH_NIBBLES * 2));
                        if (emit_page_records) {
                            send_upsert(
                                SYNC_TYPE_UPSERT_STORAGE_PAGE,
                                reinterpret_cast<unsigned char const *>(&addr),
                                sizeof(addr));
                        }
                        else {
                            // A peer below 1.3 cannot decode page records:
                            // expand the page into one slot-format upsert per
                            // non-zero slot.
                            auto const decoded =
                                decode_storage_page_leaf(node.value());
                            MONAD_ASSERT(decoded.has_value());
                            for (auto const [slot_key, slot_val] :
                                 decoded.value().slots()) {
                                auto const entry =
                                    encode_storage_db(slot_key, slot_val);
                                sync->statesync_server_send_upsert(
                                    sync->net,
                                    SYNC_TYPE_UPSERT_STORAGE,
                                    reinterpret_cast<unsigned char const *>(
                                        &addr),
                                    sizeof(addr),
                                    entry.data(),
                                    entry.size());
                                ++(*num_upserts);
                                *upsert_bytes += sizeof(addr) + entry.size();
                            }
                        }
                    }
                }
            }

            return true;
        }

        virtual void up(unsigned char const, Node const &node) override
        {
            if (depth == 0) {
                nibble = INVALID_BRANCH;
                return;
            }
            unsigned const subtrahend = 1 + node.path_nibbles_len();
            MONAD_ASSERT(depth >= subtrahend);
            depth -= subtrahend;
        }

        virtual std::unique_ptr<TraverseMachine> clone() const override
        {
            return std::make_unique<Traverse>(*this);
        }

        virtual bool
        should_visit(Node const &node, unsigned char const branch) override
        {
            if (depth == 0 && nibble == INVALID_BRANCH) {
                MONAD_ASSERT(branch != INVALID_BRANCH);
                return branch == STATE_NIBBLE || branch == CODE_NIBBLE;
            }
            auto const v =
                node.subtrie_min_version(node.to_child_index(branch));
            MONAD_ASSERT(v >= 0);
            if (static_cast<uint64_t>(v) > until) {
                return false;
            }
            return depth >= prefix.nibble_size() || prefix.get(depth) == branch;
        }
    };

    if (MONAD_UNLIKELY(!static_validate_request(rq))) {
        return false;
    }

    // load the target root to verify existence of target
    auto *const ctx = sync->context;
    auto &db = *ctx->ro;
    NodeCursor const root{db.load_root_for_version(rq.target)};
    if (!root.is_valid()) {
        LOG_INFO(
            "Request failed: target root not found for target={}", rq.target);
        return false;
    }

    [[maybe_unused]] auto const start = std::chrono::steady_clock::now();
    if (sends_header(rq)) {
        auto const header = find_header(db, rq.target - rq.prefix - 1);
        if (!header.has_value()) {
            return false;
        }
        send_upsert(
            *sync, Upsert{.type = SYNC_TYPE_UPSERT_HEADER, .v1 = *header});
        ++num_upserts;
        upsert_bytes += header->size();
    }

    if (!send_deletion(sync, rq, *ctx, &num_upserts, &upsert_bytes)) {
        return false;
    }

    auto const bytes = from_prefix(rq.prefix, rq.prefix_bytes);
    auto const finalized_root = find_finalized_root(db, root, rq.target);
    if (!finalized_root.has_value()) {
        return false;
    }

    [[maybe_unused]] auto const begin = std::chrono::steady_clock::now();
    Traverse traverse(
        sync,
        NibblesView{bytes},
        rq.from,
        rq.until,
        &num_upserts,
        &upsert_bytes,
        rq.version >= MONAD_STATESYNC_VERSION_1_3);
    if (!db.traverse(finalized_root.value(), traverse, rq.target)) {
        LOG_INFO(
            "Request failed: traverse failed for target={} prefix={} "
            "prefix_bytes={}",
            rq.target,
            rq.prefix,
            rq.prefix_bytes);
        return false;
    }
    [[maybe_unused]] auto const end = std::chrono::steady_clock::now();

    uint64_t disk_ios_submitted = 0;
    uint64_t disk_bytes_total = 0;
    if (io != nullptr) {
        disk_ios_submitted = io->total_reads_submitted() - disk_ios_start;
        disk_bytes_total = io->total_bytes_read() - disk_bytes_start;
    }

    LOG_INFO(
        "processed request prefix={} prefix_bytes={} target={} from={} "
        "until={} "
        "old_target={} overall={} traverse={}",
        rq.prefix,
        rq.prefix_bytes,
        rq.target,
        rq.from,
        rq.until,
        rq.old_target,
        std::chrono::duration_cast<std::chrono::microseconds>(end - start),
        std::chrono::duration_cast<std::chrono::microseconds>(end - begin));

    auto const elapsed_seconds =
        std::chrono::duration_cast<std::chrono::duration<double>>(end - start)
            .count();
    [[maybe_unused]] double disk_ios_per_sec = 0.0;
    [[maybe_unused]] double disk_bytes_per_sec = 0.0;
    [[maybe_unused]] double upsert_bytes_per_sec = 0.0;
    if (elapsed_seconds > 0.0) {
        disk_ios_per_sec =
            static_cast<double>(disk_ios_submitted) / elapsed_seconds;
        disk_bytes_per_sec =
            static_cast<double>(disk_bytes_total) / elapsed_seconds;
        upsert_bytes_per_sec =
            static_cast<double>(upsert_bytes) / elapsed_seconds;
    }

    LOG_INFO(
        "session metrics: disk_ios={} disk_bytes={} num_upserts={} "
        "upsert_bytes={} | disk_ios/s={:.1f} disk_bytes/s={:.1f} "
        "upsert_bytes/s={:.1f}",
        disk_ios_submitted,
        disk_bytes_total,
        num_upserts,
        upsert_bytes,
        disk_ios_per_sec,
        disk_bytes_per_sec,
        upsert_bytes_per_sec);

    return true;
}

void monad_statesync_server_handle_request(
    monad_statesync_server *const sync, monad_sync_request const rq)
{
    auto const success = statesync_server_handle_request(sync, rq);
    if (!success) {
        LOG_INFO(
            "could not handle request prefix={} from={} until={} "
            "old_target={} target={}",
            rq.prefix,
            rq.from,
            rq.until,
            rq.old_target,
            rq.target);
    }
    sync->statesync_server_send_done(
        sync->net,
        monad_sync_done{
            .success = success, .prefix = rq.prefix, .n = rq.until});
}

monad_sync_segment_done segment_ends(monad_sync_segment_status const status)
{
    monad_sync_segment_done done{};
    done.status = status;
    return done;
}

monad_sync_segment_done segment_continues(monad_sync_cursor const &next)
{
    monad_sync_segment_done done{};
    done.next = next;
    done.status = SYNC_SEGMENT_MORE;
    return done;
}

// What one segment has served, against its budget.
class Segment
{
    monad_statesync_server &sync_;
    monad_sync_request const &rq_;
    byte_string const prefix_;
    monad_sync_budget const limit_;
    monad_sync_budget spent_{};
    // Something has been served, so ending here still moves the pass forward.
    bool progressed_{false};

public:
    Segment(monad_statesync_server &sync, monad_sync_segment_request const &srq)
        : sync_{sync}
        , rq_{srq.request}
        , prefix_{from_prefix(rq_.prefix, rq_.prefix_bytes)}
        , limit_{
              .bytes = std::min(srq.budget.bytes, MAX_SEGMENT_BUDGET.bytes),
              .upserts =
                  std::min(srq.budget.upserts, MAX_SEGMENT_BUDGET.upserts),
              .work = std::min(srq.budget.work, MAX_SEGMENT_BUDGET.work)}
    {
    }

    monad_sync_request const &request() const
    {
        return rq_;
    }

    byte_string_view prefix() const
    {
        return prefix_;
    }

    monad_sync_budget const &spent() const
    {
        return spent_;
    }

    // Serves the pass's next item, a node, a deletion or the step past a
    // block's deletions, with the upsert it sends if any. Serves nothing and
    // returns false once the item would exceed the budget.
    bool serve(std::optional<Upsert> const &upsert)
    {
        uint64_t const bytes =
            upsert.has_value() ? upsert->v1.size() + upsert->v2.size() : 0;
        bool const fits =
            spent_.work < limit_.work &&
            (!upsert.has_value() || (spent_.upserts < limit_.upserts &&
                                     spent_.bytes + bytes <= limit_.bytes));
        if (progressed_ && !fits) {
            return false;
        }
        ++spent_.work;
        if (upsert.has_value()) {
            send_upsert(sync_, upsert.value());
            ++spent_.upserts;
            spent_.bytes += bytes;
        }
        progressed_ = true;
        return true;
    }

    // An ancestor of the cursor: an earlier segment served it, and this one
    // passes through it again on the way down.
    void revisit()
    {
        ++spent_.work;
    }

    size_t read_concurrency() const
    {
        uint64_t const remaining =
            limit_.work - std::min(spent_.work, limit_.work);
        return static_cast<size_t>(
            std::clamp(remaining, uint64_t{1}, MAX_SEGMENT_READS));
    }
};

// Whether every key that starts with `path` sorts before `cursor`.
bool precedes(NibblesView const path, NibblesView const cursor)
{
    auto const n = std::min(path.nibble_size(), cursor.nibble_size());
    return path.substr(0, n) < cursor.substr(0, n);
}

// What the machines of one segment's trie traversal share; each node gets its
// own machine, cloned from its parent's.
struct TrieScope
{
    Segment &segment;
    // the pass's account-hash prefix
    NibblesView prefix;
    // where this segment starts; earlier segments served every node before it
    NibblesView cursor;
    uint64_t from;
    uint64_t until;
    // where the next segment starts, once this one has stopped
    std::optional<monad_sync_cursor> next{};
};

struct SegmentTraverse final : public OrderedTraverseMachine
{
    TrieScope *scope;
    // the account whose storage lies below this node
    Address addr{};

    explicit SegmentTraverse(TrieScope &scope)
        : scope{&scope}
    {
    }

    SegmentTraverse(SegmentTraverse const &other, unsigned char const branch)
        : OrderedTraverseMachine(other, branch)
        , scope{other.scope}
        , addr{other.addr}
    {
    }

    std::unique_ptr<OrderedTraverseMachine>
    clone(unsigned char const branch) const override
    {
        return std::make_unique<SegmentTraverse>(*this, branch);
    }

    bool
    should_visit_child(Node const &node, unsigned char const branch) override
    {
        auto const parent = path();
        auto const n = parent.nibble_size();
        if (n == 0) {
            if (branch != STATE_NIBBLE && branch != CODE_NIBBLE) {
                return false;
            }
        }
        else {
            auto const v =
                node.subtrie_min_version(node.to_child_index(branch));
            MONAD_ASSERT(v >= 0);
            if (static_cast<uint64_t>(v) > scope->until) {
                return false;
            }
            unsigned const depth = n - 1u;
            if (depth < scope->prefix.nibble_size() &&
                scope->prefix.get(depth) != branch) {
                return false;
            }
        }
        // should_visit_node has ruled out that the parent precedes the cursor
        return n >= scope->cursor.nibble_size() ||
               !scope->cursor.starts_with(parent) ||
               branch >= scope->cursor.get(n);
    }

    bool should_visit_node(Node const &node, unsigned char) override
    {
        auto const p = path();
        if (precedes(p, scope->cursor)) {
            return false;
        }
        if (p.nibble_size() <= 1) {
            return true;
        }
        auto const n = std::min<unsigned>(
            p.nibble_size() - 1u, scope->prefix.nibble_size());
        if (p.substr(1, n) != scope->prefix.substr(0, n)) {
            return false;
        }
        MONAD_ASSERT(node.version >= 0);
        if (static_cast<uint64_t>(node.version) < scope->from) {
            return false;
        }
        if (p.get(0) == STATE_NIBBLE && p.nibble_size() == 1 + HASH_NIBBLES &&
            node.number_of_children() > 0) {
            MONAD_ASSERT(node.has_value());
            auto raw = node.value();
            auto const res = decode_account_db(raw);
            MONAD_ASSERT(res.has_value());
            addr = std::get<Address>(res.assume_value());
        }
        return true;
    }

    bool visit(unsigned char, Node const &node) override
    {
        auto const p = path();
        if (p < scope->cursor) {
            scope->segment.revisit();
            return true;
        }
        if (scope->segment.serve(upsert(p, node))) {
            return true;
        }
        scope->next = trie_cursor(p);
        return false;
    }

    std::optional<Upsert> upsert(NibblesView const p, Node const &node) const
    {
        MONAD_ASSERT(node.version >= 0);
        if (p.nibble_size() <= 1 || !node.has_value() ||
            static_cast<uint64_t>(node.version) > scope->until) {
            return std::nullopt;
        }
        auto const value = node.value();
        if (p.get(0) == CODE_NIBBLE) {
            MONAD_ASSERT(p.nibble_size() == 1 + HASH_NIBBLES);
            return Upsert{.type = SYNC_TYPE_UPSERT_CODE, .v1 = value};
        }
        MONAD_ASSERT(p.get(0) == STATE_NIBBLE);
        if (p.nibble_size() == 1 + HASH_NIBBLES) {
            return Upsert{.type = SYNC_TYPE_UPSERT_ACCOUNT, .v1 = value};
        }
        MONAD_ASSERT(p.nibble_size() == 1 + HASH_NIBBLES * 2);
        return Upsert{
            .type = SYNC_TYPE_UPSERT_STORAGE_PAGE,
            .v1 = byte_string_view{addr.bytes, sizeof(addr.bytes)},
            .v2 = value};
    }
};

// Leaf versions are local to a server, so a pass is the same on every server
// only if it takes every leaf, or those written in (old_target, target].
bool same_on_every_server(monad_sync_request const &rq)
{
    if (rq.until != rq.target) {
        return false;
    }
    if (rq.old_target == INVALID_BLOCK_NUM) {
        return rq.from == 0;
    }
    return rq.old_target < rq.target && rq.from == rq.old_target + 1;
}

bool validate_segment_request(monad_sync_segment_request const &srq)
{
    auto const &rq = srq.request;
    if (!static_validate_request(rq)) {
        return false;
    }
    // Segments always carry storage as page records.
    if (rq.version < MONAD_STATESYNC_VERSION_1_4) {
        LOG_INFO(
            "Invalid segment request: version={:#x} predates segments",
            rq.version);
        return false;
    }
    if (!same_on_every_server(rq)) {
        LOG_INFO(
            "Invalid segment request: from={} until={} with old_target={} "
            "target={}",
            rq.from,
            rq.until,
            rq.old_target,
            rq.target);
        return false;
    }
    auto const &cursor = srq.cursor;
    if (!is_well_formed(cursor)) {
        LOG_INFO(
            "Invalid segment request: malformed cursor phase={} "
            "path_nibbles={}",
            std::to_underlying(cursor.phase),
            cursor.path_nibbles);
        return false;
    }
    if (!lies_in_pass(rq, cursor)) {
        LOG_INFO(
            "Invalid segment request: cursor block={} outside deletions "
            "(old_target={}, target={}]",
            cursor.block,
            rq.old_target,
            rq.target);
        return false;
    }
    return true;
}

// Returns the segment's end if it ends among the deletions, or nullopt once
// they have all been served.
std::optional<monad_sync_segment_done> serve_deletions(
    Segment &segment, FinalizedDeletions &deletions,
    monad_sync_cursor const &cursor)
{
    auto const &rq = segment.request();
    auto const serve = [&segment](std::optional<Upsert> const &upsert) {
        return segment.serve(upsert);
    };
    for (uint64_t block = cursor.block; block <= rq.target; ++block) {
        auto const list = deletions.find(block);
        if (!list) {
            LOG_INFO(
                "Segment failed: deletions not found for block={} "
                "(old_target={}, target={})",
                block,
                rq.old_target,
                rq.target);
            return segment_ends(SYNC_SEGMENT_DELETIONS_UNAVAILABLE);
        }
        uint64_t const first = block == cursor.block ? cursor.index : 0;
        if (first > list->size()) {
            LOG_INFO(
                "Invalid segment request: cursor index={} past the {} "
                "deletions of block={}",
                first,
                list->size(),
                block);
            return segment_ends(SYNC_SEGMENT_INVALID_REQUEST);
        }
        for (uint64_t index = first; index < list->size(); ++index) {
            if (!with_deletion_upsert(
                    (*list)[index], segment.prefix(), serve)) {
                return segment_continues(deletions_cursor(block, index));
            }
        }
        // Counted so that a run of blocks without deletions still ends
        // within the work budget.
        if (!segment.serve(std::nullopt)) {
            return segment_continues(deletions_cursor(block, list->size()));
        }
    }
    return std::nullopt;
}

monad_sync_segment_done serve_trie(
    Segment &segment, mpt::Db &db, NodeCursor const &root,
    NibblesView const cursor)
{
    auto const &rq = segment.request();
    auto const finalized_root = find_finalized_root(db, root, rq.target);
    if (!finalized_root.has_value()) {
        return segment_ends(SYNC_SEGMENT_VERSION_UNAVAILABLE);
    }
    TrieScope scope{
        .segment = segment,
        .prefix = NibblesView{segment.prefix()},
        .cursor = cursor,
        .from = rq.from,
        .until = rq.until};
    SegmentTraverse machine{scope};
    if (!db.traverse_ordered(
            finalized_root.value(),
            machine,
            rq.target,
            segment.read_concurrency())) {
        LOG_INFO(
            "Segment failed: target={} pruned during the traversal", rq.target);
        return segment_ends(SYNC_SEGMENT_VERSION_UNAVAILABLE);
    }
    if (scope.next.has_value()) {
        return segment_continues(scope.next.value());
    }
    return segment_ends(SYNC_SEGMENT_LAST);
}

monad_sync_segment_done serve_from(
    Segment &segment, monad_statesync_server_context &ctx,
    NodeCursor const &root, monad_sync_cursor cursor)
{
    auto const &rq = segment.request();
    auto &db = *ctx.ro;
    if (cursor.phase == SYNC_CURSOR_START) {
        if (sends_header(rq)) {
            auto const header = find_header(db, rq.target - rq.prefix - 1);
            if (!header.has_value()) {
                return segment_ends(SYNC_SEGMENT_VERSION_UNAVAILABLE);
            }
            MONAD_ASSERT(segment.serve(
                Upsert{.type = SYNC_TYPE_UPSERT_HEADER, .v1 = *header}));
        }
        cursor = sends_deletions(rq) ? deletions_cursor(rq.old_target + 1, 0)
                                     : trie_cursor({});
    }
    if (cursor.phase == SYNC_CURSOR_DELETIONS) {
        auto const end = serve_deletions(segment, ctx.deletions, cursor);
        if (end.has_value()) {
            return end.value();
        }
        cursor = trie_cursor({});
    }
    return serve_trie(segment, db, root, trie_path(cursor));
}

monad_sync_segment_done serve_segment(
    monad_statesync_server &sync, monad_sync_segment_request const &srq)
{
    auto const &rq = srq.request;
    if (!validate_segment_request(srq)) {
        return segment_ends(SYNC_SEGMENT_INVALID_REQUEST);
    }
    auto &ctx = *sync.context;
    NodeCursor const root{ctx.ro->load_root_for_version(rq.target)};
    if (!root.is_valid()) {
        LOG_INFO(
            "Segment failed: target root not found for target={}", rq.target);
        return segment_ends(SYNC_SEGMENT_VERSION_UNAVAILABLE);
    }
    // The pass selects leaves by this server's own versions, which only a
    // server that executed every block in (old_target, target] can label as
    // the client needs, and holding their deletions shows it did. Any segment
    // can reach a server that did not serve the earlier ones, so check every
    // segment, whatever its cursor.
    if (sends_deletions(rq) &&
        !ctx.deletions.holds(rq.old_target + 1, rq.target)) {
        LOG_INFO(
            "Segment failed: deletions not held for (old_target={}, "
            "target={}]",
            rq.old_target,
            rq.target);
        return segment_ends(SYNC_SEGMENT_DELETIONS_UNAVAILABLE);
    }

    Segment segment{sync, srq};
    auto const done = serve_from(segment, ctx, root, srq.cursor);
    LOG_DEBUG(
        "served segment prefix={} target={} from={} until={} old_target={} "
        "phase={} status={} upserts={} bytes={} work={}",
        rq.prefix,
        rq.target,
        rq.from,
        rq.until,
        rq.old_target,
        std::to_underlying(srq.cursor.phase),
        std::to_underlying(done.status),
        segment.spent().upserts,
        segment.spent().bytes,
        segment.spent().work);
    return done;
}

template <class T>
std::optional<T> recv_message(monad_statesync_server &sync)
{
    std::array<unsigned char, sizeof(T)> buf;
    if (sync.statesync_server_recv(sync.net, buf.data(), buf.size()) !=
        static_cast<ssize_t>(buf.size())) {
        return std::nullopt;
    }
    return unaligned_load<T>(buf.data());
}

MONAD_ANONYMOUS_NAMESPACE_END

struct monad_statesync_server *monad_statesync_server_create(
    monad_statesync_server_context *const ctx,
    monad_statesync_server_network *const net,
    ssize_t (*statesync_server_recv)(
        monad_statesync_server_network *, unsigned char *, size_t),
    void (*statesync_server_send_upsert)(
        monad_statesync_server_network *, monad_sync_type,
        unsigned char const *v1, uint64_t size1, unsigned char const *v2,
        uint64_t size2),
    void (*statesync_server_send_done)(
        monad_statesync_server_network *, struct monad_sync_done),
    void (*statesync_server_send_segment_done)(
        monad_statesync_server_network *, struct monad_sync_segment_done))
{
    return new monad_statesync_server(monad_statesync_server{
        .context = ctx,
        .net = net,
        .statesync_server_recv = statesync_server_recv,
        .statesync_server_send_upsert = statesync_server_send_upsert,
        .statesync_server_send_done = statesync_server_send_done,
        .statesync_server_send_segment_done =
            statesync_server_send_segment_done});
}

void monad_statesync_server_run_once(struct monad_statesync_server *const sync)
{
    auto const type = recv_message<monad_sync_type>(*sync);
    if (!type.has_value()) {
        return;
    }
    switch (type.value()) {
    case SYNC_TYPE_REQUEST:
        if (auto const rq = recv_message<monad_sync_request>(*sync)) {
            monad_statesync_server_handle_request(sync, rq.value());
        }
        return;
    case SYNC_TYPE_SEGMENT_REQUEST:
        if (auto const srq = recv_message<monad_sync_segment_request>(*sync)) {
            sync->statesync_server_send_segment_done(
                sync->net, serve_segment(*sync, srq.value()));
        }
        return;
    default:
        MONAD_ABORT_PRINTF(
            "unexpected statesync message type %u",
            static_cast<unsigned>(type.value()));
    }
}

void monad_statesync_server_destroy(monad_statesync_server *const sync)
{
    delete sync;
}
