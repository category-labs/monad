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

#pragma once

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <category/core/bytes32.h>

#ifdef __cplusplus
extern "C"
{
#endif

typedef struct TriedbRoInner TriedbRoInner;

int triedb_open(
    char const *dbpath, TriedbRoInner **, uint64_t node_lru_max_mem);
int triedb_close(TriedbRoInner *);

// returns -1 if key not found
// if >= 0, returns length of value
int triedb_read(
    TriedbRoInner *, uint8_t const *key, uint8_t key_len_nibbles,
    uint8_t const **value, uint64_t block_id);

// true if the primary timeline is page-encoded (Monad state machine), in which
// case storage is keyed by keccak(page_key) (page_key = slot >> 7) and the leaf
// is an encoded page; otherwise storage is slot-encoded.
bool triedb_is_page_encoded(TriedbRoInner *);

// Dual-DB migration phase. Fully determines each timeline's encoding, so
// readers derive both from it. Safe on a read-only handle while the writer
// is live.
//   0 = legacy        (primary ethereum, no secondary)
//   1 = dual-timeline (primary ethereum, page secondary backfilling)
//   2 = page-encoded  (primary monad, no secondary)
//   3 = promoted      (primary monad, slot secondary kept as history)
// Phases only change offline via monad-mpt with every reader and the daemon
// stopped; a handle observes one phase for its lifetime.
uint8_t triedb_migration_phase(TriedbRoInner *);

// Storage-pool disk capacity and usage, in bytes. Zeros for in-memory /
// not-on-disk Dbs. Safe on a read-only handle while the writer is live.
typedef struct triedb_storage_stats
{
    uint64_t disk_capacity_bytes;
    uint64_t disk_used_bytes;
} triedb_storage_stats;

void triedb_storage_stats_read(TriedbRoInner *, triedb_storage_stats *out);

// Reader for the statistics sidecar a writing db publishes (the execution
// binary's --db-stats-file). Independent of the db handle: the sidecar is a
// separate path with its own lifetime, it is absent unless the writer was
// configured with one, and it carries counters that live in the writing
// process and so cannot be reached through a read-only db.
typedef struct TriedbStatsReader TriedbStatsReader;

// 0 on success, nonzero on failure: the file is absent, unreadable, or not a
// sidecar of a layout this build understands, or the arguments are bad
// (`*out` must be null on entry).
int triedb_stats_open(char const *path, TriedbStatsReader **);
void triedb_stats_close(TriedbStatsReader *);

// Lifetime totals of the writing process's trie updates. They restart at zero
// when that process does. `fast` and `slow` name the two node rings.
typedef struct triedb_update_stats
{
    uint64_t nodes_created_or_updated;
    uint64_t nreads_compaction;
    uint64_t nreads_before_compact_offset_fast;
    uint64_t nreads_before_compact_offset_slow;
    uint64_t nreads_after_compact_offset_fast;
    uint64_t nreads_after_compact_offset_slow;
    uint64_t bytes_read_before_compact_offset_fast;
    uint64_t bytes_read_before_compact_offset_slow;
    uint64_t bytes_read_after_compact_offset_fast;
    uint64_t bytes_read_after_compact_offset_slow;
    uint64_t compacted_nodes_in_fast;
    uint64_t compacted_nodes_in_slow;
    uint64_t nodes_copied_fast_to_fast_for_fast;
    uint64_t nodes_copied_fast_to_fast_for_slow;
    uint64_t nodes_copied_slow_to_fast_for_slow;
    uint64_t compacted_bytes_in_fast;
    uint64_t compacted_bytes_in_slow;
    uint64_t bytes_copied_slow_to_fast_for_slow;
    uint64_t nodes_updated_expire;
    uint64_t nreads_expire;
} triedb_update_stats;

// False if the arguments are bad, the writer predates these counters, or it
// kept republishing them for the whole retry budget; `out` is left untouched.
// All-zero is a legitimate reading from a writer that has not upserted yet,
// so it cannot double as the failure signal.
bool triedb_update_stats_read(TriedbStatsReader *, triedb_update_stats *out);

// The sidecar's thread slot count; `out` below must have room for this many.
#define TRIEDB_THREAD_IDLE_MAX 32

// Cumulative time one of the writing process's busy-polling threads spent
// with nothing to do. They restart at zero when that process does.
typedef struct triedb_thread_idle
{
    char name[16]; // NUL-terminated
    uint64_t idle_ns; // CLOCK_MONOTONIC nanoseconds
    uint64_t registered_at_ns; // CLOCK_MONOTONIC in the writing process
} triedb_thread_idle;

// Fills out[0, *count). False if the arguments are bad, the writer predates
// these counters, the section is corrupt, or the writer kept republishing it
// for the whole retry budget; `out` and `count` are then left untouched.
bool triedb_thread_idle_stats_read(
    TriedbStatsReader *, triedb_thread_idle *out, size_t *count);

// A reader's view of one trie-node cache's counters.
//
// Independent of the db handle it was opened from: the counters are refcounted
// separately, so the view stays valid after triedb_close and reading or
// closing it needs no coordination with the read path. Open it once and poll
// it at whatever rate the scraper wants.
//
// Safe to use from any thread, unlike the rest of this header. The values are
// relaxed atomics the owning thread publishes, and closing the view only drops
// a reference.
typedef struct triedb_node_cache_stats_handle triedb_node_cache_stats_handle;

// Null if `db` is null or the allocation fails. Each triedb handle owns an
// independent cache, so the view reports the handle it was opened from and
// nothing else; a handle opened only to query metadata reports zeros for its
// lifetime. A handle serving a secondary timeline caches it separately and
// that cache is not reported here.
triedb_node_cache_stats_handle *triedb_node_cache_stats_open(TriedbRoInner *);
void triedb_node_cache_stats_close(triedb_node_cache_stats_handle *);

// hits, misses and evictions are totals for the life of the cache and are
// never reset; they keep their last values once the cache is gone. used_bytes
// and entries are current levels, go down, and read zero once the cache is
// destroyed. max_bytes and max_entries are the bounds the two levels run
// against, so a reader holding only this struct can see which bound is
// binding without knowing how the cache was configured.
//
// The occupancy pair is published by one call but as two stores, so a reader
// can land between them; treat a ratio across the pair as approximate.
//
// Covers the async paths only: triedb_async_read, triedb_async_traverse and
// triedb_async_ranged_get. triedb_read and triedb_traverse are blocking and
// consult no cache, so a caller using only those sees zeros here -- which is
// not the same as an unused cache.
//
// `out` is zeroed first, so a null view reads back as an idle cache.
typedef struct triedb_node_cache_stats
{
    uint64_t hits;
    uint64_t misses;
    uint64_t evictions;
    uint64_t used_bytes;
    uint64_t entries;
    uint64_t max_bytes;
    uint64_t max_entries;
} triedb_node_cache_stats;

void triedb_node_cache_stats_read(
    triedb_node_cache_stats_handle *, triedb_node_cache_stats *out);

// Compute the storage page key for a 32-byte slot key on a page-encoded db:
// page_key = slot >> 7. Writes the 32-byte big-endian page key (the key the
// storage trie is looked up by) to out_page_key.
void triedb_compute_page_key(uint8_t const *slot_key, uint8_t *out_page_key);

// Compute the slot's offset within its page for a 32-byte slot key: the low 7
// bits of the slot key. This is the `offset` argument to
// triedb_decode_storage_page_slot.
uint8_t triedb_compute_slot_offset(uint8_t const *slot_key);

// Decode a page-encoded storage leaf (as returned by triedb_read for a
// page-encoded db, looked up with the page key) and write the 32-byte value of
// the slot at `offset` (the low 7 bits of the original slot key) to out_value.
// Returns false on decode error.
bool triedb_decode_storage_page_slot(
    uint8_t const *leaf, size_t leaf_len, uint8_t offset, uint8_t *out_value);

typedef void (*triedb_async_read_callback_fn)(
    uint8_t const *value, int length, void *user);
// calls (*completed) when read is
// complete. length is -1 if key not
// found. If >=0, returns length of
// value. Call triedb_finalize when
// done with the value.
void triedb_async_read(
    TriedbRoInner *, uint8_t const *key, uint8_t key_len_nibbles,
    uint64_t block_id, triedb_async_read_callback_fn callback, void *user);

// traverse the trie.
enum triedb_async_traverse_callback
{
    triedb_async_traverse_callback_value,
    triedb_async_traverse_callback_finished_normally,
    triedb_async_traverse_callback_finished_early
};

typedef void (*triedb_async_traverse_callback_fn)(
    enum triedb_async_traverse_callback kind, void *context,
    uint8_t const *path, size_t path_len, uint8_t const *value,
    size_t value_len);
bool triedb_traverse(
    TriedbRoInner *, uint8_t const *key, uint8_t key_len_nibbles,
    uint64_t block_id, void *context,
    triedb_async_traverse_callback_fn callback);
void triedb_async_traverse(
    TriedbRoInner *, uint8_t const *key, uint8_t key_len_nibbles,
    uint64_t block_id, void *context,
    triedb_async_traverse_callback_fn callback);
void triedb_async_ranged_get(
    TriedbRoInner *, uint8_t const *prefix_key, uint8_t prefix_len_nibbles,
    uint8_t const *min_key, uint8_t min_len_nibbles, uint8_t const *max_key,
    uint8_t max_len_nibbles, uint64_t block_id, void *context,
    triedb_async_traverse_callback_fn callback);
// pumps async reads, processing no
// more than count maximum, returning
// how many were processed.
size_t triedb_poll(TriedbRoInner *, bool blocking, size_t count);
int triedb_finalize(uint8_t const *value);

// returns MAX if doesn't exist
uint64_t triedb_latest_proposed_version(TriedbRoInner *);
// returns all-zeros if doesn't exist
monad_bytes32 triedb_latest_proposed_block_id(TriedbRoInner *);
// returns MAX if doesn't exist
uint64_t triedb_latest_voted_version(TriedbRoInner *);
// returns all-zeros if doesn't exist
monad_bytes32 triedb_latest_voted_block_id(TriedbRoInner *);
// returns MAX if doesn't exist
uint64_t triedb_latest_finalized_version(TriedbRoInner *);
// returns MAX if doesn't exist
uint64_t triedb_latest_verified_version(TriedbRoInner *);

// returns MAX if doesn't exist
// Earliest version available on any timeline.
uint64_t triedb_earliest_version(TriedbRoInner *);
// returns MAX if doesn't exist
// Latest version available on any timeline.
uint64_t triedb_latest_version(TriedbRoInner *);
// Earliest version on file in the primary timeline. Versions below it are
// only on file in the secondary (when one is active); on an archive node
// after the offline promote that is the frozen slot-encoded history.
uint64_t triedb_primary_earliest_version(TriedbRoInner *);

#pragma pack(push, 1)

typedef struct validator_data
{
    uint8_t secp_pubkey[33];
    uint8_t bls_pubkey[48];
    // big endian u256
    uint8_t stake[32];
} validator_data;

typedef struct validator_set
{
    struct validator_data *validators;
    uint64_t length;
} validator_set;

#pragma pack(pop)

void triedb_free_valset(validator_set *);

validator_set *
triedb_read_valset(TriedbRoInner *, size_t block_num, uint64_t requested_epoch);

#ifdef __cplusplus
}
#endif
