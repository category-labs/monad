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

#include <category/execution/ethereum/chain/chain_config.h>
#include <category/execution/ethereum/trace/tracer_config.h>
#include <category/rpc/overrides.h>

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C"
{
#endif

// The standard `monad_eth_simulate_config::revision`: the chain derives each
// simulated block's fork.
static int32_t const MONAD_ETH_SIMULATE_REVISION_DEFAULT = -1;

struct monad_event_ring;
struct monad_executor;

// A non-owning view of `size` bytes starting at `data`. The functions below
// decode the viewed bytes before returning, so the bytes need only remain valid
// for the duration of the call.
struct monad_byte_view
{
    uint8_t const *data;
    size_t size;
};

// Execution event recording options. A null `exec_event_ring` disables
// recording.
struct monad_executor_event_record_options
{
    struct monad_event_ring *exec_event_ring;
    bool emit_mock_consensus_events;
};

typedef struct monad_executor_result
{
    int status_code;
    int64_t gas_used;
    int64_t gas_refund;

    uint8_t *output_data;
    size_t output_data_len;

    char *message;

    // for trace (call, prestate, statediff)
    uint8_t *encoded_trace;
    size_t encoded_trace_len;
} monad_executor_result;

void monad_executor_result_release(monad_executor_result *);

struct monad_executor_pool_config
{
    // Number of threads in the pool.
    unsigned num_threads;

    // Number of fibers per thread.
    unsigned num_fibers;

    // For the eth_call pools: maximum time in milliseconds a call may wait
    // in the queue. A call picked up after this much waiting is rejected
    // without executing.
    unsigned queue_timeout_ms;

    // For the eth_call pools: execution time budget in milliseconds,
    // measured from when the call starts executing; an expired budget
    // cancels the running execution at the next VM deadline check.
    unsigned execution_timeout_ms;

    // Maximum number of requests in the queue. Request is removed from the
    // queue when it starts executing.
    unsigned queue_limit;
};

struct monad_executor_pool_state
{
    // Number of fibers in the pool.
    unsigned num_fibers;

    // Number of fibers currently executing requests.
    unsigned executing_count;

    // Number of requests in queue.
    unsigned queued_count;

    // Maximum number of requests in the queue.
    unsigned queue_limit;

    // Number of queue full conditions.
    uint64_t queue_full_count;
};

struct monad_executor_state
{
    struct monad_executor_pool_state short_tx_pool_state;
    struct monad_executor_pool_state long_tx_pool_state;
    struct monad_executor_pool_state trace_block_pool_state;
};

// A null `dbpath` creates an executor without a database (useful for testing).
// Requests then execute against an empty world in which every account is
// absent, so they only observe the state supplied by their state overrides
// (intended for testing). In this mode `node_lru_max_mem` is ignored, the
// parent and grandparent transaction contexts of `eth_simulateV1` are empty,
// block hash lookups (e.g. the BLOCKHASH opcode) fail except for blocks
// simulated by `eth_simulateV1` and its base block. Though,
// `monad_executor_run_transactions` rejects all requests.
//
// A nonzero `domain_chain_id` creates the executor of that private domain:
// `dbpath` is the domain's database, and `monad_executor_eth_call_submit` and
// `monad_executor_run_transactions` execute under the domain's rules, as the
// domain of the L1 chain the request names. `eth_simulateV1` is rejected.
struct monad_executor *monad_executor_create(
    struct monad_executor_pool_config short_tx_pool_conf,
    struct monad_executor_pool_config long_tx_pool_conf,
    struct monad_executor_pool_config block_pool_conf,
    unsigned tx_exec_num_fibers, uint64_t node_lru_max_mem, char const *dbpath,
    uint64_t domain_chain_id);

void monad_executor_destroy(struct monad_executor *);

void monad_executor_eth_call_submit(
    struct monad_executor *, enum monad_chain_config,
    struct monad_byte_view rlp_txn, struct monad_byte_view rlp_header,
    struct monad_byte_view rlp_sender, uint64_t block_number,
    struct monad_byte_view rlp_block_id, struct monad_state_override const *,
    void (*complete)(monad_executor_result *, void *user), void *user,
    enum monad_tracer_config, size_t call_tracer_max_size,
    struct monad_prestate_tracer_config);

struct monad_executor_state monad_executor_get_state(struct monad_executor *);

void monad_executor_run_transactions(
    struct monad_executor *, enum monad_chain_config,
    struct monad_byte_view rlp_header, uint64_t block_number,
    struct monad_byte_view rlp_block_id,
    struct monad_byte_view rlp_parent_block_id,
    struct monad_byte_view rlp_grandparent_block_id,
    int64_t transaction_index, /* transaction_index >= 0 implies tracing
                                        of a single transaction. */
    void (*complete)(monad_executor_result *, void *user), void *user,
    enum monad_tracer_config, struct monad_prestate_tracer_config);

// Configurable knobs for an `eth_simulateV1` request. The caller is responsible
// for initializing every field accordingly.
struct monad_eth_simulate_config
{
    enum monad_chain_config chain_config;
    // This field must be assigned either a valid `EvmRevision` or the
    // special value `MONAD_ETH_SIMULATE_REVISION_DEFAULT`. The former enables
    // pinning the chain config to a particular revision irrespectively of block
    // number / timestamp. This is useful for testing. The latter derives the
    // revision from the block number / timestamp.
    int32_t revision;
    // Maximum total gas used across all simulated blocks.
    uint64_t gas_limit;
    // Maximum number of simulated blocks, including synthetic gap blocks.
    size_t max_blocks;
    // Maximum size in bytes of the CBOR response, enforced approximately via
    // the size of the in-memory result.
    size_t max_output_size;
    // eth_simulateV1's `validation`: whether transactions are validated
    // strictly. Without it, a block without a base fee override has a zero
    // base fee rather than its parent's.
    bool validation;
    // Emit logs for native value transfers (eth_simulateV1 `traceTransfers`).
    bool emit_native_transfer_logs;
    // Record the simulated blocks as execution events. The event ring must
    // outlive the request.
    struct monad_executor_event_record_options event_record_opts;
};

void monad_executor_eth_simulate_submit(
    struct monad_executor *,
    struct monad_eth_simulate_config const *const config,
    struct monad_byte_view rlp_senders, struct monad_byte_view rlp_calls,
    uint64_t block_number, struct monad_byte_view rlp_header,
    struct monad_byte_view rlp_block_id,
    struct monad_byte_view rlp_grandparent_block_id,
    struct monad_state_override_vec const *const state_overrides,
    struct monad_block_override_vec const *const block_overrides,
    void (*complete)(monad_executor_result *, void *user), void *user);

#ifdef __cplusplus
}
#endif
