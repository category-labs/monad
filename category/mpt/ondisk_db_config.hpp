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

#include <category/mpt/config.hpp>

#include <filesystem>
#include <optional>

MONAD_MPT_NAMESPACE_BEGIN

struct StateMachine;

struct OnDiskDbConfig
{
    bool append{false};
    bool compaction{false};
    // Upserts only advance the compaction target and Db compaction passes
    // do the work. Once the target has gone deferred_compaction_max_lag
    // versions without being reached, each upsert also compacts its own
    // version's step, as with deferred_compaction off, until a pass reaches
    // the target.
    bool deferred_compaction{false};
    uint32_t deferred_compaction_max_lag{256};
    bool capture_io_latencies{false};
    bool eager_completions{false};
    bool rewind_to_latest_finalized{false};
    unsigned rd_buffers{1024};
    unsigned wr_buffers{4};
    unsigned uring_entries{512};
    std::optional<unsigned> sq_thread_cpu{0};
    std::filesystem::path dbname_path{};
    int64_t file_size_db{512}; // truncate files to this size
    unsigned concurrent_read_io_limit{1024};
    // fixed history length if contains value, otherwise rely on db to adjust
    // history length upon disk usage
    std::optional<uint64_t> fixed_history_length{std::nullopt};
    // Number of cnv chunks allocated for root-offset ring storage. All are
    // assigned to the primary ring at pool init (secondary ring starts
    // empty). On activating the secondary timeline, the primary ring shrinks
    // in half and the freed chunk(s) are handed to the secondary. On
    // deactivation the chunks are returned to the primary. Must be a power
    // of 2. Each chunk can hold 1 << 24 = 16777216 historical entries.
    uint32_t root_offsets_chunk_count{2};
    // Storage chunk capacity as a power of two (1 << n bytes). Only applied
    // when the pool is created. Smaller chunks give tests finer disk-usage
    // granularity on small db files.
    uint32_t chunk_capacity{28};
    // When set, the db maps this path shared and writes the trie update
    // counters into it after every upsert, for an out-of-process scraper to
    // read. See category/mpt/db_stats_shm.hpp.
    std::optional<std::filesystem::path> stats_file_path{std::nullopt};
};

struct ReadOnlyOnDiskDbConfig
{
    bool disable_mismatching_storage_pool_check{
        false}; // risk of severe data loss
    bool capture_io_latencies{false};
    bool eager_completions{false};
    unsigned rd_buffers{1024};
    unsigned uring_entries{128};
    // default to disable sqpoll kernel thread since now ReadOnlyDb uses
    // blocking read
    std::optional<unsigned> sq_thread_cpu{std::nullopt};
    std::filesystem::path dbname_path;
    unsigned concurrent_read_io_limit{600};
    uint64_t node_lru_max_mem{100ul << 20}; // 100MB
};

MONAD_MPT_NAMESPACE_END
