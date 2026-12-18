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

use std::fmt::Debug;

use alloy_consensus::{
    Receipt, Signed, TxEip1559, TxEip2930, TxEip4844, TxEip4844Variant, TxEip7702, TxLegacy,
};
use alloy_eips::{Decodable2718, Encodable2718};
use alloy_primitives::{Signature, U256};
use alloy_rlp::{Decodable, Encodable, Header};
use monad_transaction::{ReceiptEnvelope, TxEnvelope, TxType};

fn frame(list: bool, length: usize, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    Header {
        list,
        payload_length: length,
    }
    .encode(&mut out);
    out.extend_from_slice(payload);
    out
}

fn transactions() -> Vec<TxEnvelope> {
    let signature = Signature::new(U256::from(1), U256::from(1), false);
    let mut txs = vec![
        Signed::new_unhashed(TxLegacy::default(), signature).into(),
        Signed::new_unhashed(TxEip2930::default(), signature).into(),
        Signed::new_unhashed(TxEip1559::default(), signature).into(),
        Signed::new_unhashed(TxEip4844Variant::from(TxEip4844::default()), signature).into(),
        Signed::new_unhashed(TxEip7702::default(), signature).into(),
    ];
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../test/data/monad_type40_vectors.json"
    ))
    .unwrap();
    for vector in fixture["vectors"].as_array().unwrap() {
        let raw = hex::decode(
            vector["canonical"]
                .as_str()
                .unwrap()
                .trim_start_matches("0x"),
        )
        .unwrap();
        if matches!(vector["name"].as_str(), Some("wide-fees" | "wide-chain-id")) {
            assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
        } else {
            txs.push(TxEnvelope::decode_2718_exact(&raw).unwrap());
        }
    }
    txs
}

fn receipts() -> Vec<ReceiptEnvelope> {
    [
        TxType::Legacy,
        TxType::Eip2930,
        TxType::Eip1559,
        TxType::Eip4844,
        TxType::Eip7702,
        TxType::Monad,
    ]
    .into_iter()
    .map(|ty| ReceiptEnvelope::try_from_typed(ty, Receipt::default().with_bloom()).unwrap())
    .collect()
}

fn assert_streamable<
    T: Encodable2718 + Decodable2718 + Encodable + Decodable + Debug + PartialEq,
>(
    values: Vec<T>,
) {
    let stream = values
        .iter()
        .flat_map(alloy_rlp::encode)
        .collect::<Vec<_>>();
    let mut remaining = stream.as_slice();
    for value in &values {
        let before = remaining;
        assert_eq!(T::network_decode(&mut remaining).unwrap(), *value);
        let consumed = &before[..before.len() - remaining.len()];
        assert_eq!(alloy_rlp::encode(value), consumed);
        assert_eq!(alloy_rlp::decode_exact::<T>(consumed).unwrap(), *value);
        // The network wrapper is not part of a typed envelope's trie commitment.
        assert_eq!(T::decode_2718_exact(&value.encoded_2718()).unwrap(), *value);
    }
    assert!(remaining.is_empty());
    let list = frame(true, stream.len(), &stream);
    assert_eq!(alloy_rlp::decode_exact::<Vec<T>>(list).unwrap(), values);
}

fn assert_rejected<T: Decodable2718 + Decodable + Debug>(bytes: &[u8]) {
    assert!(T::network_decode(&mut &bytes[..]).is_err(), "{bytes:02x?}");
    assert!(alloy_rlp::decode_exact::<T>(bytes).is_err());
    if !bytes.is_empty() {
        let list = frame(true, bytes.len(), bytes);
        assert!(alloy_rlp::decode_exact::<Vec<T>>(list).is_err());
    }
}

fn assert_native_framing<T: Encodable2718 + Encodable + Decodable2718 + Decodable + Debug>(
    values: Vec<T>,
) {
    let sibling = alloy_rlp::encode(&values[0]);
    for value in values
        .iter()
        .filter(|v| v.type_flag() == Some(monad_transaction::MONAD_TX_TYPE))
    {
        let raw = value.encoded_2718();
        assert_rejected::<T>(&raw);
        for items in [
            [raw.as_slice(), sibling.as_slice()].concat(),
            [sibling.as_slice(), raw.as_slice()].concat(),
            [sibling.as_slice(), raw.as_slice(), sibling.as_slice()].concat(),
        ] {
            assert!(alloy_rlp::decode_exact::<Vec<T>>(frame(true, items.len(), &items)).is_err());
        }
        for length in 1..raw.len() {
            assert_rejected::<T>(&frame(false, length, &raw));
        }
        let with_suffix = [raw, vec![0x80]].concat();
        assert_rejected::<T>(&frame(false, with_suffix.len(), &with_suffix));
    }
}

fn assert_ethereum_parity<T, E>(values: Vec<T>)
where
    T: Decodable + Encodable + Encodable2718,
    E: Decodable + Encodable + Encodable2718,
{
    let legacy = alloy_rlp::encode(&values[0]);
    for value in values
        .iter()
        .filter(|v| v.type_flag() != Some(monad_transaction::MONAD_TX_TYPE))
    {
        let raw = value.encoded_2718();
        for item in [
            alloy_rlp::encode(value),
            raw.clone(),
            alloy_rlp::encode([vec![0], raw].concat().as_slice()),
        ] {
            // Compare both the item decoder's cursor and whole-list decoding.
            let stream = [item.as_slice(), legacy.as_slice()].concat();
            let (mut actual, mut expected) = (stream.as_slice(), stream.as_slice());
            assert_eq!(
                T::decode(&mut actual).ok().map(|v| v.encoded_2718()),
                E::decode(&mut expected).ok().map(|v| v.encoded_2718())
            );
            assert_eq!(actual, expected);
            for items in [
                item.clone(),
                [legacy.as_slice(), item.as_slice()].concat(),
                stream,
            ] {
                let list = frame(true, items.len(), &items);
                assert_eq!(
                    alloy_rlp::decode_exact::<Vec<T>>(&list)
                        .ok()
                        .map(alloy_rlp::encode),
                    alloy_rlp::decode_exact::<Vec<E>>(&list)
                        .ok()
                        .map(alloy_rlp::encode)
                );
            }
        }
    }
}

#[test]
fn ethereum_network_framing_matches_alloy() {
    assert_ethereum_parity::<_, alloy_consensus::TxEnvelope>(transactions());
    assert_ethereum_parity::<_, alloy_consensus::ReceiptEnvelope>(receipts());
}

#[test]
fn mixed_transaction_network_stream_preserves_canonical_bytes() {
    assert_streamable(transactions());
}

#[test]
fn mixed_receipt_network_stream_preserves_canonical_bytes() {
    assert_streamable(receipts());
}

#[test]
fn native_transaction_network_items_require_exact_rlp_framing() {
    assert_native_framing(transactions());
}

#[test]
fn native_receipt_network_items_require_exact_rlp_framing() {
    assert_native_framing(receipts());
    let receipt = receipts().pop().unwrap();
    let raw = receipt.encoded_2718();
    let mut body = &raw[1..];
    let mut fields = Header::decode_bytes(&mut body, true).unwrap().to_vec();
    fields.push(alloy_rlp::EMPTY_LIST_CODE);
    let extended = [vec![0x40], frame(true, fields.len(), &fields)].concat();
    assert!(ReceiptEnvelope::decode_2718_exact(&extended).is_err());
    assert_rejected::<ReceiptEnvelope>(&frame(false, extended.len(), &extended));
}

#[test]
fn ethereum_envelope_json_matches_alloy_for_each_type() {
    for tx in transactions().into_iter().filter(|tx| !tx.is_monad()) {
        let bytes = tx.encoded_2718();
        let upstream = alloy_consensus::TxEnvelope::decode_2718_exact(&bytes).unwrap();
        assert_eq!(
            serde_json::to_string(&tx).unwrap(),
            serde_json::to_string(&upstream).unwrap()
        );
    }
}
