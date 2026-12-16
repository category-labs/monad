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

use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
};

use alloy_consensus::{transaction::RlpEcdsaEncodableTx, SignableTransaction};
use alloy_eips::Encodable2718;
use alloy_primitives::{Signature, U256};
use monad_transaction::{TxEnvelope, TxMonad};

struct CountingAllocator;
thread_local! { static ALLOCATIONS: Cell<usize> = const { Cell::new(0) }; }

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[test]
fn lengths_and_preallocated_encoding_do_not_allocate() {
    let tx = TxMonad {
        input: vec![0x80; 65_536].into(),
        ..Default::default()
    };
    let signature = Signature::new(U256::ONE, U256::MAX, true);
    let envelope: TxEnvelope = tx.clone().into_signed(signature).into();
    let mut out = Vec::with_capacity(envelope.encode_2718_len());
    let before = ALLOCATIONS.with(Cell::get);
    let signed_len = envelope.encode_2718_len();
    let preimage_len = tx.payload_len_for_signature();
    let fields = tx.rlp_encoded_fields_length();
    tx.encode_for_signing(&mut out);
    assert_eq!(out.len(), preimage_len);
    out.clear();
    tx.rlp_encode_fields(&mut out);
    assert_eq!(out.len(), fields);
    out.clear();
    envelope.encode_2718(&mut out);
    assert_eq!(out.len(), signed_len);
    assert_eq!(ALLOCATIONS.with(Cell::get) - before, 0);
    let submission = tx.encode_submission(&signature);
    assert_eq!(ALLOCATIONS.with(Cell::get) - before, 1);
    assert_eq!(submission.capacity(), submission.len());
}
