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

pub(crate) use self::bindings::{
    monad_bytes32, triedb_async_ranged_get, triedb_async_read, triedb_async_read_callback_fn,
    triedb_async_traverse, triedb_async_traverse_callback, triedb_async_traverse_callback_fn,
    triedb_async_traverse_callback_triedb_async_traverse_callback_finished_early,
    triedb_async_traverse_callback_triedb_async_traverse_callback_finished_normally,
    triedb_async_traverse_callback_triedb_async_traverse_callback_value, triedb_close,
    triedb_compute_page_key, triedb_compute_slot_offset, triedb_decode_storage_page_slot,
    triedb_earliest_version, triedb_finalize, triedb_free_valset, triedb_is_page_encoded,
    triedb_latest_finalized_version, triedb_latest_proposed_block_id,
    triedb_latest_proposed_version, triedb_latest_verified_version, triedb_latest_voted_block_id,
    triedb_latest_voted_version, triedb_migration_phase, triedb_node_cache_stats,
    triedb_node_cache_stats_close, triedb_node_cache_stats_handle, triedb_node_cache_stats_open,
    triedb_node_cache_stats_read, triedb_open, triedb_poll, triedb_primary_earliest_version,
    triedb_read, triedb_read_valset, triedb_stats_close, triedb_stats_open, triedb_storage_stats,
    triedb_storage_stats_read, triedb_thread_idle, triedb_thread_idle_stats_read, triedb_traverse,
    triedb_update_stats, triedb_update_stats_read, TriedbRoInner, TriedbStatsReader,
    TRIEDB_THREAD_IDLE_MAX,
};
pub use self::bindings::{validator_data, validator_set};

#[allow(
    dead_code,
    non_camel_case_types,
    non_upper_case_globals,
    non_snake_case
)]
mod bindings {
    include!(concat!(env!("OUT_DIR"), "/bindings.rs"));
}
