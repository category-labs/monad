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
use alloy_eips::{
    eip2930::{AccessList, AccessListItem},
    Encodable2718,
};
use alloy_primitives::{Address, Signature, B256, U256};
use monad_transaction::{MonadAuth, TxEnvelope, TxMonad};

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
    let populated = AccessList(vec![AccessListItem {
        address: Address::with_last_byte(1),
        storage_keys: vec![B256::with_last_byte(2), B256::with_last_byte(3)],
    }]);
    for access_list in [None, Some(AccessList::default()), Some(populated)] {
        let tx = TxMonad {
            access_list,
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
        let owned = envelope.encoded_2718();
        assert_eq!(ALLOCATIONS.with(Cell::get) - before, 1);
        assert_eq!(owned, out);
        let mut network = Vec::with_capacity(envelope.network_len());
        let before = ALLOCATIONS.with(Cell::get);
        envelope.network_encode(&mut network);
        assert_eq!(network.len(), envelope.network_len());
        assert_eq!(ALLOCATIONS.with(Cell::get), before);
        let submission = tx.encode_submission(&MonadAuth::Ecdsa(signature));
        assert_eq!(ALLOCATIONS.with(Cell::get) - before, 1);
        assert_eq!(submission.capacity(), submission.len());
    }
}

#[test]
fn native_receipt_encodes_into_preallocated_output() {
    let receipt = monad_transaction::ReceiptEnvelope::from_status(
        monad_transaction::TxType::Monad,
        true,
        21_000,
        vec![alloy_primitives::Log::new_unchecked(
            alloy_primitives::Address::ZERO,
            vec![alloy_primitives::B256::ZERO],
            alloy_primitives::Bytes::from_static(&[1, 2, 3]),
        )],
        Default::default(),
    );
    let mut encoded = Vec::with_capacity(receipt.encode_2718_len());
    let before = ALLOCATIONS.with(Cell::get);
    receipt.encode_2718(&mut encoded);
    assert_eq!(ALLOCATIONS.with(Cell::get), before);
    assert_eq!(encoded.len(), receipt.encode_2718_len());
}
