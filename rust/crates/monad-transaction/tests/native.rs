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

use alloy_consensus::{
    transaction::Recovered, Receipt, ReceiptWithBloom, SignableTransaction, Signed, Transaction,
    TxLegacy,
};
use alloy_eips::{Decodable2718, Encodable2718};
use alloy_primitives::{keccak256, Address, Bloom, Bytes, Signature, B256, U256};
use alloy_rlp::{Decodable, Encodable, Header};
use monad_transaction::{rpc, ReceiptEnvelope, TxEnvelope, TxType};
use serde::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Vector {
    name: String,
    sender: Address,
    signing_payload: String,
    signing_hash: B256,
    canonical: String,
    hash: B256,
    submission: String,
}

fn vectors() -> Vec<Vector> {
    #[derive(Deserialize)]
    struct Fixture {
        vectors: Vec<Vector>,
    }
    serde_json::from_str::<Fixture>(include_str!(
        "../../../../test/data/monad_type40_vectors.json"
    ))
    .unwrap()
    .vectors
}
// Validly signed transactions whose SENDER names another account.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Unauthenticated {
    name: String,
    signer: Address,
    declared_sender: Address,
    signing_payload: String,
    signing_hash: B256,
    canonical: String,
    hash: B256,
}

fn unauthenticated() -> Vec<Unauthenticated> {
    #[derive(Deserialize)]
    struct Fixture {
        unauthenticated: Vec<Unauthenticated>,
    }
    serde_json::from_str::<Fixture>(include_str!(
        "../../../../test/data/monad_type40_vectors.json"
    ))
    .unwrap()
    .unauthenticated
}
fn vector(name: &str) -> Vector {
    vectors().into_iter().find(|v| v.name == name).unwrap()
}
fn bytes(hex: &str) -> Vec<u8> {
    hex::decode(hex.strip_prefix("0x").unwrap()).unwrap()
}
fn list(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    Header {
        list: true,
        payload_length: data.len(),
    }
    .encode(&mut out);
    out.extend_from_slice(data);
    out
}
fn raw_items(mut input: &[u8]) -> Vec<Vec<u8>> {
    let mut items = Vec::new();
    while !input.is_empty() {
        let before = input;
        let header = Header::decode(&mut input).unwrap();
        input = &input[header.payload_length..];
        items.push(before[..before.len() - input.len()].to_vec());
    }
    items
}
fn change_features(raw: &[u8], change: impl FnOnce(&mut Vec<Vec<u8>>)) -> Vec<u8> {
    let mut body = &raw[1..];
    let body = Header::decode_bytes(&mut body, true).unwrap();
    let fields = raw_items(body);
    let mut encoded_features = fields[1].as_slice();
    let mut features = raw_items(Header::decode_bytes(&mut encoded_features, true).unwrap());
    change(&mut features);
    let fields = [fields[0].clone(), list(&features.concat())].concat();
    [vec![0x40], list(&fields)].concat()
}

#[test]
fn sdk_vectors_agree_on_bytes_hash_digest_sender_and_network_framing() {
    for v in vectors() {
        let raw = bytes(&v.canonical);
        if matches!(v.name.as_str(), "wide-fees" | "wide-chain-id") {
            assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
            assert!(TxEnvelope::decode_submission(&bytes(&v.submission)).is_err());
            continue;
        }
        let tx = TxEnvelope::decode_2718_exact(&raw).unwrap();
        assert_eq!(tx.encoded_2718(), raw, "{}", v.name);
        assert_eq!(*tx.hash(), v.hash, "{}", v.name);
        assert_eq!(tx.signature_hash(), v.signing_hash, "{}", v.name);
        assert_eq!(tx.recover_signer().unwrap(), v.sender, "{}", v.name);
        let native = tx.as_monad().unwrap();
        assert_eq!(native.tx().encoded_for_signing(), bytes(&v.signing_payload));
        assert_eq!(
            native.tx().encode_submission(native.signature()),
            bytes(&v.submission)
        );
        assert_eq!(
            TxEnvelope::decode_submission(&bytes(&v.submission)).unwrap(),
            tx
        );
        assert_ne!(keccak256(bytes(&v.submission)), v.hash);
        let network = alloy_rlp::encode(&tx);
        assert_eq!(TxEnvelope::decode(&mut network.as_slice()).unwrap(), tx);
        assert_eq!(tx.authenticate().unwrap(), v.sender, "{}", v.name);
        let json = serde_json::to_value(&tx).unwrap();
        if native.tx().sender.is_none() {
            assert_eq!(serde_json::from_value::<TxEnvelope>(json).unwrap(), tx);
        }
        // RPC objects carry `from`, which also restores a signed SENDER.
        let rpc = rpc::Transaction {
            inner: Recovered::new_unchecked(tx.clone(), v.sender),
            ..Default::default()
        };
        let json = serde_json::to_value(&rpc).unwrap();
        assert_eq!(
            serde_json::from_value::<rpc::Transaction>(json)
                .unwrap()
                .into_inner(),
            tx,
            "{}",
            v.name
        );
    }
}

#[test]
fn sender_must_name_the_signer() {
    use alloy_consensus::crypto::secp256k1;
    use monad_transaction::AuthError;

    for v in unauthenticated() {
        let raw = bytes(&v.canonical);
        let tx = TxEnvelope::decode_2718_exact(&raw).unwrap();
        assert_eq!(tx.encoded_2718(), raw, "{}", v.name);
        assert_eq!(*tx.hash(), v.hash);
        assert_eq!(tx.signature_hash(), v.signing_hash);
        let native = tx.as_monad().unwrap();
        assert_eq!(native.tx().sender, Some(v.declared_sender));
        assert_eq!(native.tx().encoded_for_signing(), bytes(&v.signing_payload));
        // The signature is valid, but SENDER names a different account.
        assert_eq!(
            secp256k1::recover_signer(tx.signature().unwrap(), tx.signature_hash()).unwrap(),
            v.signer
        );
        assert_eq!(
            tx.authenticate(),
            Err(AuthError::SenderMismatch {
                declared: v.declared_sender,
                recovered: v.signer,
            })
        );
        assert!(tx.recover_signer().is_err());
        assert!(tx.recover_signer_unchecked().is_err());
        assert!(tx.clone().try_into_recovered().is_err());
    }

    // SENDER is signed: without it the digest, and so the signer, change.
    let v = vector("sender-transfer");
    let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
    let native = tx.as_monad().unwrap();
    let mut stripped = native.tx().clone();
    stripped.sender = None;
    let stripped: TxEnvelope = stripped
        .into_signed(*native.signature().as_ecdsa().unwrap())
        .into();
    assert_ne!(stripped.signature_hash(), tx.signature_hash());
    assert_ne!(stripped.authenticate().ok(), Some(v.sender));
}

#[test]
fn sender_feature_is_one_address_after_the_fees() {
    use monad_transaction::SubmissionDecodeError::UnsupportedFeature;

    let base = bytes(&vector("sender-transfer").canonical);
    let entry = |key: u8, value: &[u8]| list(&[&[key][..], value].concat());
    let last = |features: &Vec<Vec<u8>>| features.len() - 1;
    // The SENDER value is exactly one 20-byte string.
    for value in [
        vec![0x80],
        alloy_rlp::encode([1u8; 19]),
        alloy_rlp::encode([1u8; 21]),
        list(&alloy_rlp::encode([1u8; 20])),
    ] {
        let raw = change_features(&base, |features| {
            let i = last(features);
            features[i] = entry(0x0c, &value);
        });
        assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
    }
    // Keys stay strictly ascending, so SENDER cannot precede the fees or repeat.
    let swapped = change_features(&base, |features| {
        let i = last(features);
        features.swap(i - 1, i);
    });
    let repeated = change_features(&base, |features| {
        let sender = features[last(features)].clone();
        features.push(sender);
    });
    for raw in [swapped, repeated] {
        assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
    }
    // AUTH_LIST (0x05) and AUTH_LIST_FLEX (0x0d) are not decoded.
    let auth_list = change_features(&base, |features| features.insert(3, entry(0x05, &[0xc0])));
    let flex_list = change_features(&base, |features| features.push(entry(0x0d, &[0xc0])));
    for (raw, key) in [(auth_list, 0x05), (flex_list, 0x0d)] {
        assert!(matches!(
            TxEnvelope::decode_submission_with_error(&with_auxiliary(&raw, &[0xc0])),
            Err(UnsupportedFeature(k)) if k == key
        ));
    }
}

#[test]
fn rpc_objects_carry_sender_as_from() {
    let v = vector("sender-transfer");
    let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
    let rpc = rpc::Transaction {
        inner: Recovered::new_unchecked(tx.clone(), v.sender),
        ..Default::default()
    };
    let json = serde_json::to_value(&rpc).unwrap();
    // The eth namespace has no SENDER field.
    assert!(json.get("sender").is_none());
    assert_eq!(json["from"], serde_json::json!(v.sender));
    assert_eq!(
        serde_json::from_value::<TxEnvelope>(json.clone()).unwrap(),
        tx
    );
    // Another `from` fails the hash check with and without SENDER.
    let mut wrong = json.clone();
    wrong["from"] = serde_json::json!(Address::repeat_byte(2));
    assert!(serde_json::from_value::<TxEnvelope>(wrong.clone()).is_err());
    assert!(serde_json::from_value::<rpc::Transaction>(wrong).is_err());
    // Without `from`, the decoder cannot know that SENDER was signed.
    let mut bare = json;
    bare.as_object_mut().unwrap().remove("from");
    assert!(serde_json::from_value::<TxEnvelope>(bare).is_err());
}

#[test]
fn commitment_boundaries_reject_wrong_framing_auxiliary_and_suffixes() {
    for v in vectors() {
        let canonical = bytes(&v.canonical);
        let submission = bytes(&v.submission);
        assert!(TxEnvelope::decode_submission(&canonical).is_err());
        assert!(TxEnvelope::decode_2718_exact(&submission).is_err());
        for len in 0..canonical.len() {
            assert!(TxEnvelope::decode_2718_exact(&canonical[..len]).is_err());
        }
        assert!(TxEnvelope::decode_2718_exact(&[canonical, vec![0x80]].concat()).is_err());
        let mut body = &submission[1..];
        let fields = raw_items(Header::decode_bytes(&mut body, true).unwrap());
        for aux in [vec![0x80], vec![0xc1, 0x80], vec![0xc0, 0xc0]] {
            let raw = [
                vec![0x40],
                list(&[fields[0].clone(), fields[1].clone(), aux].concat()),
            ]
            .concat();
            assert!(TxEnvelope::decode_submission(&raw).is_err());
        }
    }
}

#[test]
fn rejects_noncanonical_missing_and_unsupported_features() {
    let raw = bytes(&vectors()[1].canonical);
    type FeatureMutation = Box<dyn FnOnce(&mut Vec<Vec<u8>>)>;
    let mutations: Vec<FeatureMutation> = vec![
        Box::new(|f| f.swap(0, 1)),
        Box::new(|f| f.insert(1, f[0].clone())),
        Box::new(|f| {
            f.remove(0);
        }),
        Box::new(|f| f.insert(3, vec![0xc2, 0x05, 0xc0])),
        Box::new(|f| f.push(vec![0xc2, 0x08, 0xc0])),
        Box::new(|f| f[0] = vec![0xc2, 0x01, 0x00]),
        Box::new(|f| f[0] = vec![0xc3, 0x01, 0x81, 0x01]),
        Box::new(|f| f[0] = vec![0xc4, 0x81, 0x01, 0x80, 0x80]),
        Box::new(|f| f[0] = [vec![0xcb, 0x01, 0x89], vec![0x01; 9]].concat()),
        // A child claims bytes beyond its feature's parent boundary.
        Box::new(|f| f[2] = vec![0xcb, 3, 0xc9, 0xc2, 1, 0x80, 0xc2, 2, 0x80, 0xc2, 3, 0x80]),
        Box::new(|f| f[2] = vec![0xc3, 0x03, 0xf8, 0xff]),
        Box::new(|f| f[3] = vec![0xc2, 0x06, 0xc0]),
        Box::new(|f| f[3] = vec![0xc6, 0x06, 0xc3, 0x02, 0x01, 0x01, 0x80]),
    ];
    for mutate in mutations {
        assert!(TxEnvelope::decode_2718_exact(&change_features(&raw, mutate)).is_err());
    }
}

#[test]
fn absence_and_empty_access_list_have_distinct_commitments() {
    let vectors = vectors();
    let absent = TxEnvelope::decode_2718_exact(&bytes(&vectors[1].canonical)).unwrap();
    let empty = TxEnvelope::decode_2718_exact(&bytes(&vectors[2].canonical)).unwrap();
    assert!(absent.access_list().is_none());
    assert!(empty.access_list().unwrap().is_empty());
    assert_ne!(absent.signature_hash(), empty.signature_hash());
    assert_ne!(absent.hash(), empty.hash());
}

#[test]
fn low_s_is_a_validity_rule_and_never_a_decode_rewrite() {
    let tx = TxEnvelope::decode_2718_exact(&bytes(&vectors()[1].canonical)).unwrap();
    let signed = tx.as_monad().unwrap();
    let order = U256::from_str_radix(
        "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        16,
    )
    .unwrap();
    let sig = signed.signature().as_ecdsa().unwrap();
    let high: TxEnvelope = signed
        .tx()
        .clone()
        .into_signed(Signature::new(sig.r(), order - sig.s(), !sig.v()))
        .into();
    let decoded = TxEnvelope::decode_2718_exact(&high.encoded_2718()).unwrap();
    assert_eq!(decoded, high);
    assert_ne!(decoded.hash(), tx.hash());
    assert!(decoded.recover_signer().is_err());
    for sig in [
        Signature::new(U256::ZERO, U256::ONE, false),
        Signature::new(order, U256::ONE, false),
        Signature::new(U256::ONE, U256::ZERO, false),
    ] {
        let bad: TxEnvelope = signed.tx().clone().into_signed(sig).into();
        assert!(bad.recover_signer().is_err());
    }
}

#[test]
fn post_state_receipts_can_only_be_constructed_for_ethereum() {
    let receipt = Receipt::<alloy_primitives::Log> {
        status: B256::repeat_byte(3).into(),
        ..Default::default()
    }
    .with_bloom();
    assert!(ReceiptEnvelope::try_from_typed(TxType::Monad, receipt.clone()).is_err());
    let legacy = ReceiptEnvelope::try_from_typed(TxType::Legacy, receipt).unwrap();
    assert_eq!(
        ReceiptEnvelope::decode_2718_exact(&legacy.encoded_2718()).unwrap(),
        legacy
    );
}

#[test]
fn native_receipt_requires_four_fields_and_boolean_status() {
    let receipt = ReceiptWithBloom {
        receipt: Receipt {
            status: true.into(),
            cumulative_gas_used: 21000,
            logs: vec![],
        },
        logs_bloom: Bloom::ZERO,
    };
    let native = ReceiptEnvelope::Monad(receipt.clone().try_into().unwrap());
    let mut fields = alloy_rlp::encode(true);
    21000u64.encode(&mut fields);
    Bloom::ZERO.encode(&mut fields);
    fields.push(0xc0);
    let expected = [vec![0x40], list(&fields)].concat();
    assert_eq!(native.encoded_2718(), expected);
    assert_eq!(native.encode_2718_len(), expected.len());
    assert_eq!(
        ReceiptEnvelope::decode_2718_exact(&expected).unwrap(),
        native
    );
    let mut ethereum_as_native = ReceiptEnvelope::Eip1559(receipt).encoded_2718();
    ethereum_as_native[0] = 0x40;
    assert_eq!(ethereum_as_native, expected);
    for status in [alloy_rlp::encode(2u8), alloy_rlp::encode([1u8; 32])] {
        let invalid = list(&[&status[..], &fields[1..]].concat());
        assert!(ReceiptEnvelope::decode_2718_exact(&[vec![0x40], invalid].concat()).is_err());
    }
    fields[0] = 0x80;
    let failed = ReceiptEnvelope::decode_2718_exact(&[vec![0x40], list(&fields)].concat()).unwrap();
    assert!(!failed.status());
    fields.push(0xc0);
    assert!(ReceiptEnvelope::decode_2718_exact(&[vec![0x40], list(&fields)].concat()).is_err());
}

#[test]
fn rpc_roundtrip_retains_native_widths_and_ethereum_gas_price() {
    let native = TxEnvelope::decode_2718_exact(&bytes(&vectors()[1].canonical)).unwrap();
    let legacy = TxEnvelope::Legacy(Signed::new_unhashed(
        TxLegacy {
            gas_price: 2000000000,
            ..Default::default()
        },
        Signature::new(U256::ONE, U256::ONE, false),
    ));
    let sig = *legacy.signature().unwrap();
    let blob = alloy_consensus::TxEip4844Variant::from(alloy_consensus::TxEip4844::default());
    for tx in [
        native,
        legacy,
        alloy_consensus::TxEip2930::default()
            .into_signed(sig)
            .into(),
        alloy_consensus::TxEip1559::default()
            .into_signed(sig)
            .into(),
        blob.into_signed(sig).into(),
        alloy_consensus::TxEip7702::default()
            .into_signed(sig)
            .into(),
    ] {
        for block_timestamp in [Some(1), None] {
            let rpc = rpc::Transaction {
                effective_gas_price: Some(tx.effective_gas_price(Some(1))),
                inner: Recovered::new_unchecked(tx.clone(), Address::ZERO),
                block_hash: Some(B256::ZERO),
                block_number: Some(1),
                transaction_index: Some(0),
                block_timestamp,
            };
            let encoded = serde_json::to_value(&rpc).unwrap();
            let upstream = alloy_rpc_types::Transaction {
                inner: rpc.inner.clone(),
                block_hash: rpc.block_hash,
                block_number: rpc.block_number,
                transaction_index: rpc.transaction_index,
                effective_gas_price: rpc.effective_gas_price,
                block_timestamp: rpc.block_timestamp,
            };
            assert_eq!(
                serde_json::to_string(&rpc).unwrap(),
                serde_json::to_string(&upstream).unwrap()
            );
            assert_eq!(
                encoded["from"],
                serde_json::to_value(Address::ZERO).unwrap()
            );
            assert_eq!(
                encoded["gasPrice"],
                serde_json::json!(format!("{:#x}", rpc.effective_gas_price.unwrap()))
            );
            assert_eq!(
                serde_json::from_value::<rpc::Transaction>(encoded).unwrap(),
                rpc
            );
        }
    }
}

#[test]
fn native_and_ethereum_effective_fees_follow_the_same_rules() {
    use alloy_consensus::{SignableTransaction, Transaction, TxEip1559};
    let ethereum = TxEip1559 {
        max_fee_per_gas: 100,
        max_priority_fee_per_gas: 10,
        ..Default::default()
    };
    let native = monad_transaction::TxMonad {
        max_fee_per_gas: 100,
        max_priority_fee_per_gas: 10,
        ..Default::default()
    };
    let sig = Signature::new(U256::ONE, U256::ONE, false);
    let wrapped: TxEnvelope = ethereum.clone().into_signed(sig).into();
    let native: TxEnvelope = native.into_signed(sig).into();
    for base_fee in [None, Some(0), Some(50), Some(95), Some(100), Some(101)] {
        let expected = ethereum.effective_gas_price(base_fee);
        assert_eq!(wrapped.effective_gas_price(base_fee), expected);
        assert_eq!(native.effective_gas_price(base_fee), expected);
    }
}

#[test]
fn fee_history_reward_preserves_uint128_quantities() {
    let history = rpc::FeeHistory {
        oldest_block: 1,
        base_fee_per_gas: vec![1, 2],
        gas_used_ratio: vec![0.5],
        reward: Some(vec![vec![u128::MAX]]),
        ..Default::default()
    };
    let json = serde_json::to_string(&history).unwrap();
    assert_eq!(json.matches("\"reward\"").count(), 1);
    assert_eq!(
        serde_json::from_str::<rpc::FeeHistory>(&json).unwrap(),
        history
    );
}

#[test]
fn trie_roots_commit_canonical_transactions_and_four_field_receipts() {
    fn single_leaf_root(value: &[u8]) -> B256 {
        // RLP(0) is 0x80; the leaf's even-length compact path is 0x20,0x80.
        let mut leaf = alloy_rlp::encode(alloy_primitives::Bytes::from_static(&[0x20, 0x80]));
        alloy_primitives::Bytes::copy_from_slice(value).encode(&mut leaf);
        keccak256(list(&leaf))
    }
    let vector = &vectors()[1];
    let canonical = bytes(&vector.canonical);
    let tx = TxEnvelope::decode_2718_exact(&canonical).unwrap();
    assert_eq!(
        alloy_consensus::proofs::calculate_transaction_root(&[tx]),
        single_leaf_root(&canonical)
    );
    assert_ne!(
        single_leaf_root(&canonical),
        single_leaf_root(&bytes(&vector.submission))
    );

    let receipt = ReceiptEnvelope::from_status(TxType::Monad, true, 21000, vec![], Bloom::ZERO);
    assert_eq!(
        alloy_consensus::proofs::calculate_receipt_root(std::slice::from_ref(&receipt)),
        single_leaf_root(&{
            let mut expected =
                ReceiptEnvelope::from_status(TxType::Eip1559, true, 21000, vec![], Bloom::ZERO)
                    .encoded_2718();
            expected[0] = 0x40;
            expected
        })
    );
}

#[test]
fn native_numeric_bounds_preserve_canonical_bytes_and_signing_traits() {
    let fixture = TxEnvelope::decode_2718_exact(&bytes(&vectors()[1].canonical)).unwrap();
    let mut tx = fixture.as_monad().unwrap().tx().clone();
    tx.set_chain_id(u64::MAX);
    tx.max_fee_per_gas = u128::MAX;
    tx.max_priority_fee_per_gas = u128::MAX;
    tx.value = U256::MAX;
    let signing = tx.encoded_for_signing();
    assert_eq!(tx.payload_len_for_signature(), signing.len());
    assert_eq!(tx.signature_hash(), keccak256(&signing));
    let signature = *fixture.signature().unwrap();
    let envelope: TxEnvelope = tx.clone().into_signed(signature).into();
    let canonical = envelope.encoded_2718();
    assert_eq!(TxEnvelope::decode_2718_exact(&canonical).unwrap(), envelope);
    assert_eq!(
        TxEnvelope::decode_submission(&tx.encode_submission(&signature.into())).unwrap(),
        envelope
    );
    assert_eq!(*envelope.hash(), keccak256(&canonical));
    assert_eq!(envelope.chain_id(), Some(u64::MAX));
    assert_eq!(envelope.value(), U256::MAX);
    assert_eq!(envelope.effective_gas_price(Some(u64::MAX)), u128::MAX);
    let json = serde_json::to_value(&envelope).unwrap();
    assert_eq!(json["chainId"], "0xffffffffffffffff");
    assert_eq!(json["maxFeePerGas"], "0xffffffffffffffffffffffffffffffff");
    assert_eq!(
        serde_json::from_value::<TxEnvelope>(json.clone()).unwrap(),
        envelope
    );

    // Mutate the wire representation independently of the bounded Rust fields.
    for field in ["chainId", "maxFeePerGas", "maxPriorityFeePerGas"] {
        let overflow = U256::ONE << if field == "chainId" { 64 } else { 128 };
        let mut bad_json = json.clone();
        bad_json[field] = serde_json::json!(format!("{overflow:#x}"));
        assert!(serde_json::from_value::<TxEnvelope>(bad_json).is_err());
        let bad = if field == "chainId" {
            let mut body = &canonical[1..];
            let mut fields = raw_items(Header::decode_bytes(&mut body, true).unwrap());
            fields[0] = alloy_rlp::encode(overflow);
            [vec![0x40], list(&fields.concat())].concat()
        } else {
            change_features(&canonical, |features| {
                let (tip, cap) = if field == "maxFeePerGas" {
                    (U256::from(u128::MAX), overflow)
                } else {
                    (overflow, U256::from(u128::MAX))
                };
                let fees = [alloy_rlp::encode(tip), alloy_rlp::encode(cap)].concat();
                *features.last_mut().unwrap() = list(&[vec![7], list(&fees)].concat());
            })
        };
        assert!(TxEnvelope::decode_2718_exact(&bad).is_err(), "{field}");
        let mut body = &bad[1..];
        let fields = Header::decode_bytes(&mut body, true).unwrap();
        let submission = [vec![0x40], list(&[fields, &[0xc0]].concat())].concat();
        assert!(
            TxEnvelope::decode_submission(&submission).is_err(),
            "{field}"
        );
    }
}

#[test]
fn native_rpc_gas_price_never_saturates() {
    let envelope = TxEnvelope::decode_2718_exact(&bytes(&vectors()[1].canonical)).unwrap();
    let rpc = rpc::Transaction {
        inner: Recovered::new_unchecked(envelope, Address::ZERO),
        effective_gas_price: Some(u128::MAX),
        ..Default::default()
    };
    let mut json = serde_json::to_value(&rpc).unwrap();
    assert_eq!(
        serde_json::from_value::<rpc::Transaction>(json.clone()).unwrap(),
        rpc
    );
    assert!(serde_json::from_value::<TxEnvelope>(json.clone()).is_ok());
    json["gasPrice"] = serde_json::json!(format!("{:#x}", U256::ONE << 128));
    assert!(serde_json::from_value::<TxEnvelope>(json.clone()).is_err());
    assert!(serde_json::from_value::<rpc::Transaction>(json).is_err());
}

#[test]
fn encoded_lengths_match_at_rlp_boundaries() {
    for v in vectors().into_iter().filter(|v| {
        matches!(
            v.name.as_str(),
            "devnet-transfer" | "access-list" | "empty-access-list" | "creation"
        )
    }) {
        let fixture = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
        for (size, byte) in [
            (0, 0),
            (1, 0x7f),
            (1, 0x80),
            (54, 0),
            (55, 0),
            (56, 1),
            (255, 0xff),
            (256, 1),
            (65536, 0),
        ] {
            let mut tx = fixture.as_monad().unwrap().tx().clone();
            tx.input = vec![byte; size].into();
            let digest = tx.encoded_for_signing();
            assert_eq!(tx.payload_len_for_signature(), digest.len());
            let signed: TxEnvelope = tx.into_signed(*fixture.signature().unwrap()).into();
            let canonical = signed.encoded_2718();
            assert_eq!(canonical.len(), signed.encode_2718_len());
            assert_eq!(signed.length(), alloy_rlp::encode(&signed).len());
            assert_eq!(TxEnvelope::decode_2718_exact(&canonical).unwrap(), signed);
            assert_eq!(
                TxEnvelope::decode_submission(&signed.encode_submission()).unwrap(),
                signed
            );
        }
    }
}

fn with_auxiliary(canonical: &[u8], auxiliary: &[u8]) -> Vec<u8> {
    let mut body = &canonical[1..];
    let fields = Header::decode_bytes(&mut body, true).unwrap();
    [vec![0x40], list(&[fields, auxiliary].concat())].concat()
}

#[test]
fn raw_submission_classifies_only_well_framed_unsupported_features() {
    use monad_transaction::SubmissionDecodeError::{Malformed, UnsupportedFeature};
    let raw = bytes(&vectors()[1].canonical);
    let submit = |entries: &[Vec<u8>]| {
        let canonical = change_features(&raw, |features| features.extend_from_slice(entries));
        with_auxiliary(&canonical, &[0xc0])
    };
    let feature = |payload: &[u8]| list(&[&[0x21], payload].concat());
    let unknown = feature(&[0xc1, 0xc0]);
    let valid = submit(std::slice::from_ref(&unknown));
    assert!(matches!(
        TxEnvelope::decode_submission_with_error(&valid),
        Err(UnsupportedFeature(0x21))
    ));
    for invalid in [
        submit(&[unknown.clone(), unknown]),
        submit(&[feature(&[])]),
        submit(&[feature(&[0xc0, 0x80])]),
        submit(&[feature(&[0xc1, 0xbf])]),
        [valid, vec![0xc0]].concat(),
    ] {
        assert!(matches!(
            TxEnvelope::decode_submission_with_error(&invalid),
            Err(Malformed(_))
        ));
    }
}

#[test]
fn future_features_can_supply_missing_call_fields_and_auxiliary_witnesses() {
    use monad_transaction::SubmissionDecodeError::{Malformed, UnsupportedFeature};

    let base = bytes(&vectors()[1].canonical);
    let entry = |key: u8, value: &[u8]| list(&[&[key][..], value].concat());
    let partial = change_features(&base, |features| {
        // Only the destination is in cleartext.
        features[2] = entry(3, &list(&entry(8, &alloy_rlp::encode([1u8; 20]))));
    });
    // Encryption and a future authentication use unassigned test keys.
    let encrypted = change_features(&partial, |features| {
        features.push(entry(
            0x21,
            &list(&[vec![1], alloy_rlp::encode([2u8; 32])].concat()),
        ));
    });
    let future_auth = change_features(&base, |features| {
        features.remove(3); // Replaces the baseline ECDSA signature.
        features.push(entry(0x22, &list(&[1, 0x80, 0x80])));
    });
    let witness = entry(1, &alloy_rlp::encode(&b"witness"[..]));
    let aux = list(&witness);
    let invalid_destination = change_features(&encrypted, |features| {
        features[2] = entry(3, &list(&entry(8, &[1])));
    });
    for (canonical, auxiliary, key) in [
        (&encrypted, &aux[..], 0x21),
        (&encrypted, &[0xc0][..], 0x21),
        (&future_auth, &[0xc0][..], 0x22),
        (&future_auth, &aux[..], 0x22),
    ] {
        assert!(matches!(
            TxEnvelope::decode_submission_with_error(&with_auxiliary(canonical, auxiliary)),
            Err(UnsupportedFeature(k)) if k == key
        ));
        assert!(TxEnvelope::decode_2718_exact(canonical).is_err());
    }
    for raw in [
        with_auxiliary(&partial, &[0xc0]),
        with_auxiliary(&base, &aux),
        with_auxiliary(&invalid_destination, &aux),
        with_auxiliary(&encrypted, &[0x80]),
        with_auxiliary(&encrypted, &list(&[0x01])),
        with_auxiliary(&encrypted, &list(&entry(1, &[]))),
        with_auxiliary(&encrypted, &list(&entry(1, &[0xc0, 0x80]))),
        with_auxiliary(&encrypted, &list(&entry(1, &[0xc1, 0xbf]))),
        with_auxiliary(&encrypted, &list(&[witness.clone(), witness].concat())),
    ] {
        assert!(matches!(
            TxEnvelope::decode_submission_with_error(&raw),
            Err(Malformed(_))
        ));
    }
}

#[test]
fn public_empty_access_lists_recover_the_signed_presence_from_the_hash() {
    for name in ["devnet-transfer", "empty-access-list"] {
        let v = vectors().into_iter().find(|v| v.name == name).unwrap();
        let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
        let mut json = serde_json::to_value(&tx).unwrap();
        json["accessList"] = serde_json::json!([]);
        json["from"] = serde_json::json!(v.sender);
        for auth in [None, Some(serde_json::json!([]))] {
            if let Some(auth) = auth {
                json["authorizationList"] = auth;
            }
            let bare = serde_json::from_value::<TxEnvelope>(json.clone());
            if tx.access_list().is_none() {
                assert!(bare.is_err());
            } else {
                assert_eq!(bare.unwrap(), tx);
            }
            let rpc: rpc::Transaction = serde_json::from_value(json.clone()).unwrap();
            assert_eq!(rpc.inner.inner(), &tx);
            assert_eq!(rpc.inner.inner().hash(), &v.hash);
            let mut wrong_hash = json.clone();
            wrong_hash["hash"] = serde_json::json!(B256::ZERO);
            assert!(serde_json::from_value::<rpc::Transaction>(wrong_hash).is_err());
        }
        // Exercise both an exactly matching envelope and a projected RPC response.
        for value in [serde_json::to_value(&tx).unwrap(), json] {
            for auth in [
                serde_json::json!([{}]),
                serde_json::json!(["garbage"]),
                serde_json::json!(123),
                serde_json::Value::Null,
                serde_json::json!({}),
                serde_json::json!(""),
            ] {
                let mut invalid = value.clone();
                invalid["from"] = serde_json::json!(v.sender);
                invalid["authorizationList"] = auth;
                let bare = serde_json::from_value::<TxEnvelope>(invalid.clone()).unwrap_err();
                let rpc = serde_json::from_value::<rpc::Transaction>(invalid).unwrap_err();
                for error in [bare, rpc] {
                    assert!(error.to_string().contains("authorizationList"), "{error}");
                }
            }
        }
    }
}

#[test]
fn signed_creation_accepts_omitted_to_and_gas_limit_alias() {
    let v: Value = serde_json::from_str(include_str!(
        "../../../../test/data/monad_type40_vectors.json"
    ))
    .unwrap();
    let raw = v["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["name"] == "creation")
        .unwrap()["canonical"]
        .as_str()
        .unwrap();
    let bytes: Bytes = raw.parse().unwrap();
    let tx = TxEnvelope::decode_2718_exact(&bytes).unwrap();
    let mut json = serde_json::to_value(&tx).unwrap();
    let fields = json.as_object_mut().unwrap();
    assert!(fields.remove("to").unwrap().is_null());
    let gas = fields.remove("gas").unwrap();
    fields.insert("gasLimit".into(), gas);
    let decoded: TxEnvelope = serde_json::from_value(json).unwrap();
    assert_eq!(decoded.encoded_2718(), bytes);
    assert_eq!(decoded.hash(), tx.hash());
    let output = serde_json::to_value(decoded).unwrap();
    assert!(output.get("gas").is_some());
    assert!(output.get("gasLimit").is_none());
}

#[test]
fn signed_typed_transaction_preserves_signature_and_canonical_identity() {
    let vector = vectors()
        .into_iter()
        .find(|v| v.name == "devnet-transfer")
        .unwrap();
    let raw = bytes(&vector.canonical);
    let envelope = TxEnvelope::decode_2718_exact(&raw).unwrap();
    let low = *envelope.signature().unwrap();
    let typed = monad_transaction::TypedTransaction::from(envelope);
    assert_eq!(typed.signature_hash(), vector.signing_hash);
    let order = U256::from_str_radix(
        "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        16,
    )
    .unwrap();
    let high = Signature::new(low.r(), order - low.s(), !low.v());
    for sig in [low, high] {
        let tx = TxEnvelope::from(typed.clone().into_signed(sig));
        let encoded = tx.encoded_2718();
        let decoded = TxEnvelope::decode_2718_exact(&encoded).unwrap();
        assert_eq!(*tx.signature().unwrap(), sig);
        assert_eq!(decoded.signature(), tx.signature());
        assert_eq!(*decoded.hash(), keccak256(&encoded));
        assert_eq!(*tx.hash(), *decoded.hash());
        assert_eq!(encoded == raw, sig == low);
        assert_eq!(tx.recover_signer().is_ok(), sig == low);
    }
}

#[test]
fn unknown_typed_receipt_leaves_the_body_untouched() {
    use alloy_eips::eip2718::Eip2718Error;
    for ty in [0, 5, 0x41, 0x7f] {
        let data = [0xff];
        let mut body = &data[..];
        assert!(
            matches!(ReceiptEnvelope::typed_decode(ty, &mut body), Err(Eip2718Error::UnexpectedType(t)) if t == ty)
        );
        assert_eq!(body, data);
    }
    let envelope = ReceiptEnvelope::from_status(
        TxType::Monad,
        true,
        21_000,
        Vec::<alloy_primitives::Log>::new(),
        Bloom::ZERO,
    );
    let ReceiptEnvelope::Monad(receipt) = envelope else {
        unreachable!()
    };
    assert_eq!(receipt.inner().receipt.cumulative_gas_used, 21_000);
    assert_eq!(receipt.into_inner().receipt.cumulative_gas_used, 21_000);
}

#[test]
fn deeply_nested_opaque_feature_classifies_without_recursion() {
    use monad_transaction::SubmissionDecodeError;
    let mut headers = Vec::new();
    let mut length = 1;
    for _ in 0..10_000 {
        let header = Header {
            list: true,
            payload_length: length,
        };
        length = header.length_with_payload();
        headers.push(header);
    }
    let mut pair = vec![0x21];
    for header in headers.into_iter().rev() {
        header.encode(&mut pair);
    }
    pair.push(alloy_rlp::EMPTY_LIST_CODE);
    let canonical = change_features(&bytes(&vectors()[1].canonical), |features| {
        features.push(list(&pair))
    });
    assert!(matches!(
        TxEnvelope::decode_submission_with_error(&with_auxiliary(&canonical, &[0xc0])),
        Err(SubmissionDecodeError::UnsupportedFeature(0x21))
    ));
}

#[test]
fn sender_encoding_edge_cases() {
    use monad_transaction::AuthError;

    let v = vector("sender-transfer");
    let base = bytes(&v.canonical);
    let address = alloy_rlp::encode(v.sender);
    let last = |features: &Vec<Vec<u8>>| features.len() - 1;
    for entry in [
        // A third item after the address
        list(&[&[0x0c][..], &address, &[0x80]].concat()),
        // The address under the long form of a string header
        list(&[&[0x0c, 0xb8, 0x14][..], v.sender.as_slice()].concat()),
        // The key as a one-byte string instead of the byte itself
        list(&[&[0x81, 0x0c][..], &address].concat()),
    ] {
        let raw = change_features(&base, |features| {
            let i = last(features);
            features[i] = entry;
        });
        assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
    }

    // The zero address is a valid encoding that no signer produces.
    let zero = change_features(&base, |features| {
        let i = last(features);
        features[i] = list(&[&[0x0c][..], &alloy_rlp::encode(Address::ZERO)].concat());
    });
    let tx = TxEnvelope::decode_2718_exact(&zero).unwrap();
    assert!(matches!(
        tx.authenticate(),
        Err(AuthError::SenderMismatch { declared, .. }) if declared == Address::ZERO
    ));
}

#[test]
fn every_path_applies_the_sender_rule() {
    use monad_transaction::AuthError;

    for u in unauthenticated() {
        // The RPC submission form decodes, and authentication still fails.
        let tx =
            TxEnvelope::decode_submission(&with_auxiliary(&bytes(&u.canonical), &[0xc0])).unwrap();
        let mismatch = AuthError::SenderMismatch {
            declared: u.declared_sender,
            recovered: u.signer,
        };
        assert_eq!(tx.authenticate(), Err(mismatch));
        // A signer recovered elsewhere goes through the same check.
        assert_eq!(tx.authenticate_recovered(u.signer), Err(mismatch));
        let native = tx.as_monad().unwrap();
        assert_eq!(native.tx().check_sender(u.signer), Err(mismatch));
        // Signed<TxMonad, MonadAuth> has no alloy recovery, so none can skip SENDER.
        assert_eq!(native.signature().as_ecdsa().map(|_| ()), Some(()));
    }
    // Every decodable vector: the wide ones exceed this crate's field widths.
    for v in vectors() {
        if matches!(v.name.as_str(), "wide-fees" | "wide-chain-id") {
            continue;
        }
        let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
        assert_eq!(
            tx.authenticate_recovered(v.sender),
            Ok(v.sender),
            "{}",
            v.name
        );
    }
}

#[test]
fn rpc_objects_resolve_a_projected_access_list_and_sender_together() {
    // The specification shows an absent access list as [], and SENDER only as `from`.
    let v = vector("sender-transfer");
    let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
    assert!(tx.as_monad().unwrap().tx().access_list.is_none());
    let rpc = rpc::Transaction {
        inner: Recovered::new_unchecked(tx.clone(), v.sender),
        ..Default::default()
    };
    let mut json = serde_json::to_value(&rpc).unwrap();
    json["accessList"] = serde_json::json!([]);
    let decoded = serde_json::from_value::<rpc::Transaction>(json).unwrap();
    assert_eq!(decoded.inner.inner(), &tx);
}

#[test]
fn a_malformed_from_is_an_error() {
    let v = vector("devnet-transfer");
    let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
    let json = serde_json::to_value(&tx).unwrap();
    for (from, valid) in [
        (serde_json::Value::Null, true),
        (serde_json::json!(v.sender), true),
        (serde_json::json!("0x1234"), false),
        (serde_json::json!(7), false),
    ] {
        let mut object = json.clone();
        object["from"] = from;
        assert_eq!(serde_json::from_value::<TxEnvelope>(object).is_ok(), valid);
    }
}
