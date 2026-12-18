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

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C"
{
#endif

enum monad_sync_type : uint8_t
{
    SYNC_TYPE_REQUEST = 0,
    SYNC_TYPE_TARGET = 1,
    SYNC_TYPE_DONE = 2,
    SYNC_TYPE_UPSERT_CODE = 3,
    SYNC_TYPE_UPSERT_ACCOUNT = 4,
    SYNC_TYPE_UPSERT_STORAGE = 5,
    SYNC_TYPE_UPSERT_ACCOUNT_DELETE = 6,
    SYNC_TYPE_UPSERT_STORAGE_DELETE = 7,
    SYNC_TYPE_UPSERT_HEADER = 8,
    // One page-encoded storage leaf: the 20-byte address followed by the page
    // leaf verbatim, exactly as the server holds it, page key included.
    SYNC_TYPE_UPSERT_STORAGE_PAGE = 9,
    // A monad_sync_segment_request follows. The server answers with the
    // segment's upserts, then SYNC_TYPE_SEGMENT_DONE.
    SYNC_TYPE_SEGMENT_REQUEST = 10,
    // A monad_sync_segment_done follows.
    SYNC_TYPE_SEGMENT_DONE = 11,
};

static_assert(sizeof(enum monad_sync_type) == 1);
static_assert(alignof(enum monad_sync_type) == 1);

struct monad_sync_request
{
    uint64_t prefix;
    uint8_t prefix_bytes;
    uint64_t target;
    uint64_t from;
    uint64_t until;
    uint64_t old_target;
    // protocol version the requester speaks; the server serves the newest wire
    // this permits. Authoritative only on requests arriving at a server, where
    // bft sets it from the requesting peer's negotiated version. On a request
    // the local client generates, bft substitutes its own version before the
    // request reaches the network, so the value set here reaches only an
    // in-process server.
    uint32_t version;
};

static_assert(sizeof(struct monad_sync_request) == 56);
static_assert(alignof(struct monad_sync_request) == 8);

struct monad_sync_done
{
    bool success;
    uint64_t prefix;
    uint64_t n;
};

static_assert(sizeof(struct monad_sync_done) == 24);
static_assert(alignof(struct monad_sync_done) == 8);

// The longest trie path a pass serves: the state or code nibble, then an
// account hash and a storage page key of 64 nibbles each.
#define MONAD_SYNC_CURSOR_MAX_NIBBLES 129

enum monad_sync_cursor_phase : uint8_t
{
    SYNC_CURSOR_START = 0,
    SYNC_CURSOR_DELETIONS = 1,
    SYNC_CURSOR_TRIE = 2,
};

// The first item of a pass not yet served. A pass serves its block header,
// then the deletions of each block in (old_target, target] in list order, then
// the nodes of the finalized trie in key order. Cursors order the same way.
// Every server lists a block's deletions in the same order. A cursor names the
// same item on every server, but the byte budget may end a segment from it
// at a different item: an account's value holds an incarnation local to the
// server.
struct monad_sync_cursor
{
    // DELETIONS: the block, and the position in its deletion list counted
    // before filtering by prefix, up to the list's length
    uint64_t block;
    uint64_t index;
    enum monad_sync_cursor_phase phase;
    // TRIE: the node's path from the finalized root, two nibbles to a byte,
    // high nibble first
    uint8_t path_nibbles;
    uint8_t path[(MONAD_SYNC_CURSOR_MAX_NIBBLES + 1) / 2];
    // zero; padding would go on the wire with whatever it held
    uint8_t reserved[5];
};

static_assert(sizeof(struct monad_sync_cursor) == 88);
static_assert(alignof(struct monad_sync_cursor) == 8);

// Limits on one segment, each lowered to the server's own maximum. A segment
// ends before the first item that would exceed one, but always serves at least
// one item, so every segment moves its pass forward.
struct monad_sync_budget
{
    // sum of the upserts' payload sizes
    uint64_t bytes;
    uint64_t upserts;
    // the block header, trie nodes visited, deletions scanned and blocks of
    // deletions passed, whether served or not. A segment that resumes inside
    // the trie also counts the nodes above its cursor, at most one per nibble
    // of the path, even past this limit.
    uint64_t work;
};

static_assert(sizeof(struct monad_sync_budget) == 24);
static_assert(alignof(struct monad_sync_budget) == 8);

// The pass ends at its target and takes either every leaf (from 0, no
// old_target) or the leaves written after old_target (from old_target + 1):
// only those passes are the same on every server.
struct monad_sync_segment_request
{
    struct monad_sync_request request;
    struct monad_sync_cursor cursor;
    struct monad_sync_budget budget;
};

static_assert(sizeof(struct monad_sync_segment_request) == 168);
static_assert(alignof(struct monad_sync_segment_request) == 8);

// A segment may fail after sending upserts, so a client applies none of a
// segment's upserts until its status is MORE or LAST.
enum monad_sync_segment_status : uint8_t
{
    // the pass continues at `next`
    SYNC_SEGMENT_MORE = 0,
    // the pass is complete
    SYNC_SEGMENT_LAST = 1,
    // Also the answer to an index past the end of a block's deletions, which a
    // client cannot catch when a peer names it, so restart the pass rather
    // than resend.
    SYNC_SEGMENT_INVALID_REQUEST = 2,
    // the server lacks the target, or the block whose header the pass sends;
    // another peer may hold it
    SYNC_SEGMENT_VERSION_UNAVAILABLE = 3,
    // the server lacks the deletions of a block in (old_target, target]
    SYNC_SEGMENT_DELETIONS_UNAVAILABLE = 4,
};

struct monad_sync_segment_done
{
    struct monad_sync_cursor next; // SYNC_SEGMENT_MORE only
    enum monad_sync_segment_status status;
    uint8_t reserved[7]; // zero, as in monad_sync_cursor
};

static_assert(sizeof(struct monad_sync_segment_done) == 96);
static_assert(alignof(struct monad_sync_segment_done) == 8);

#ifdef __cplusplus
}
#endif
