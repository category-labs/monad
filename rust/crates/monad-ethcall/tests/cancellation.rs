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

//! Tests that cancellation does not leak results.
//!
//! A request can be cancelled after its completion callback has sent the
//! result, but before the result is received.
//!
//! The test measures memory held by the C allocator, which the executor's
//! results come from, so it is restricted to glibc.

#![cfg(all(target_os = "linux", target_env = "gnu"))]

use std::{
    future::Future,
    pin::pin,
    sync::{Arc, Condvar, Mutex},
    task::{Context, Poll},
    time::Duration,
};

use alloy_consensus::{Header, Signed, TxEnvelope, TxLegacy};
use alloy_primitives::{Address, Bytes, Signature, TxKind, B256, U256};
use futures::task::{waker, ArcWake};
use monad_ethcall::{
    ffi::PoolConfig,
    overrides::{StateOverrideObject, StateOverrideSet},
    ChainId, EthCallRequest, MonadExecutor, MonadTracer,
};

/// Size of each call's return data, and so of each result's output buffer.
const RETURN_SIZE: u32 = 1 << 20;

/// Number of calls cancelled after completion. Leaking each of their results
/// would grow the heap by this many times `RETURN_SIZE`.
const CANCELLED_CALLS: usize = 64;

/// A waker that records being woken, so that the test can wait for it.
#[derive(Default)]
struct WakeSignal {
    woken: Mutex<bool>,
    cond: Condvar,
}

impl ArcWake for WakeSignal {
    fn wake_by_ref(arc_self: &Arc<Self>) {
        *arc_self.woken.lock().unwrap() = true;
        arc_self.cond.notify_all();
    }
}

impl WakeSignal {
    fn wait(&self) {
        let woken = self.woken.lock().unwrap();
        let timed_out = self
            .cond
            .wait_timeout_while(woken, Duration::from_secs(60), |woken| !*woken)
            .unwrap()
            .1
            .timed_out();
        assert!(!timed_out, "the request never completed");
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    loop {
        let signal = Arc::new(WakeSignal::default());
        let waker = waker(signal.clone());
        if let Poll::Ready(output) = future.as_mut().poll(&mut Context::from_waker(&waker)) {
            return output;
        }
        signal.wait();
    }
}

/// Bytes the C allocator has handed out and not yet had back, across all
/// threads.
fn heap_in_use() -> usize {
    // SAFETY: `mallinfo2` only reads allocator statistics.
    let info = unsafe { libc::mallinfo2() };
    info.uordblks + info.hblkhd
}

/// Code that returns `size` zero bytes: PUSHn size, PUSH0, RETURN.
fn code_returning(size: u32) -> Bytes {
    let size = size.to_be_bytes();
    let leading_zeros = size.iter().take_while(|byte| **byte == 0).count();
    let immediate = &size[leading_zeros.min(size.len() - 1)..];
    let mut code = vec![0x5f + immediate.len() as u8];
    code.extend_from_slice(immediate);
    code.extend_from_slice(&[0x5f, 0xf3]);
    code.into()
}

#[test]
fn results_of_calls_cancelled_after_completion_are_freed() {
    let pool = PoolConfig {
        num_threads: 1,
        num_fibers: 2,
        timeout_sec: 60,
        queue_limit: 100,
    };
    let executor = MonadExecutor::new_null_db(pool, pool, pool, 2, 0);

    let contract = Address::repeat_byte(0xca);
    let state_override_set = StateOverrideSet::from([(
        contract,
        StateOverrideObject {
            code: Some(code_returning(RETURN_SIZE)),
            ..Default::default()
        },
    )]);
    // Within the low gas limit, so every call runs in the same pool.
    let transaction = TxEnvelope::Legacy(Signed::new_unchecked(
        TxLegacy {
            gas_limit: 8_000_000,
            to: TxKind::Call(contract),
            ..Default::default()
        },
        Signature::new(U256::from(1), U256::from(1), false),
        B256::ZERO,
    ));
    let block_header = Header {
        number: 1000,
        gas_limit: 30_000_000,
        ..Default::default()
    };
    let request = || EthCallRequest {
        chain_id: ChainId::MonadDevnet,
        transaction: &transaction,
        block_header: &block_header,
        sender: Address::repeat_byte(0xde),
        block_number: block_header.number,
        block_id: None,
        state_override_set: &state_override_set,
        tracer: MonadTracer::NoopTracer,
        call_tracer_max_size: 0,
        gas_specified: true,
    };

    // Completed calls first: they check that each result carries the expected
    // return data, and they warm up caches that would otherwise count as
    // growth below.
    for _ in 0..4 {
        let success = block_on(executor.eth_call(request())).expect("the call failed");
        assert_eq!(success.output_data.len(), RETURN_SIZE as usize);
    }

    let before = heap_in_use();
    let mut cancelled = 0;
    let mut attempts = 0;
    while cancelled < CANCELLED_CALLS {
        attempts += 1;
        assert!(
            attempts <= 10 * CANCELLED_CALLS,
            "calls kept completing during their first poll"
        );
        let signal = Arc::new(WakeSignal::default());
        let waker = waker(signal.clone());
        let mut call = Box::pin(executor.eth_call(request()));
        if call
            .as_mut()
            .poll(&mut Context::from_waker(&waker))
            .is_pending()
        {
            // The callback has sent the result once the call is woken.
            // Dropping the call now leaves the result in the channel.
            signal.wait();
            cancelled += 1;
        }
        drop(call);
    }

    // Leaking each result would grow the heap by its output buffer. Allow a
    // quarter of that for unrelated allocations, and for the last result,
    // which the executor may still be freeing.
    let growth = heap_in_use().saturating_sub(before);
    let leaked_if_broken = CANCELLED_CALLS * RETURN_SIZE as usize;
    assert!(
        growth < leaked_if_broken / 4,
        "the heap grew by {growth} bytes over {CANCELLED_CALLS} cancelled calls; \
         leaking all of their results would grow it by {leaked_if_broken}"
    );
}
