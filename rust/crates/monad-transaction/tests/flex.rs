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

//! FLEX_AUTH vectors signed with OpenSSL by scripts/fixtures/generate-flex-auth-vectors.py.
//! Signature verification is C++; monad-flex-auth runs these vectors through it. Here a stub
//! verifier stands in, so that the checks which need no verifier can be tested on their own.

use alloy_consensus::transaction::{Recovered, SignerRecoverable};
use alloy_eips::{Decodable2718, Encodable2718};
use alloy_primitives::{keccak256, Address, Signature, B256, U256};
use alloy_rlp::Header;
use monad_transaction::{
    flex, rpc, AuthError, FlexAuth, MonadAuth, SubmissionDecodeError, TxEnvelope,
};
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Vector {
    name: String,
    scheme: u8,
    pp: String,
    sender: Option<Address>,
    signing_payload: String,
    signing_hash: B256,
    canonical: String,
    hash: B256,
    submission: String,
    #[serde(default)]
    stage: Option<String>,
}

#[derive(Deserialize)]
struct Fixture {
    vectors: Vec<Vector>,
    invalid: Vec<Vector>,
}

fn fixture() -> Fixture {
    serde_json::from_str(include_str!(
        "../../../../test/data/monad_type40_flex_vectors.json"
    ))
    .unwrap()
}

fn bytes(hex: &str) -> Vec<u8> {
    alloy_primitives::hex::decode(hex).unwrap()
}

// Stub verifiers: what remains is everything that needs no verifier.
fn accept(_: u8, _: &[u8], _: &[u8; 32], _: &[u8]) -> bool {
    true
}

fn reject(_: u8, _: &[u8], _: &[u8; 32], _: &[u8]) -> bool {
    false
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
fn flex_vectors_keep_their_bytes_hash_and_digest() {
    for v in fixture().vectors {
        let sender = v.sender.unwrap();
        let raw = bytes(&v.canonical);
        let tx = TxEnvelope::decode_2718_exact(&raw).unwrap();
        let native = tx.as_monad().unwrap();
        let auth = native.signature().as_flex().expect("FLEX_AUTH");
        assert_eq!(auth.scheme_id, v.scheme, "{}", v.name);
        assert_eq!(auth.pp.as_ref(), bytes(&v.pp));
        assert_eq!(tx.encoded_2718(), raw);
        assert_eq!(*tx.hash(), v.hash);
        assert_eq!(*tx.hash(), keccak256(&raw));
        // The signing form empties only the signature
        assert_eq!(
            native.tx().flex_signing_payload(auth.scheme_id, &auth.pp),
            bytes(&v.signing_payload)
        );
        assert_eq!(tx.signature_hash(), v.signing_hash);
        assert_eq!(native.tx().sender, Some(sender));
        assert_eq!(flex::address(auth.scheme_id, &auth.pp), sender);
        assert_eq!(
            flex::scheme_lengths(auth.scheme_id),
            Some((auth.pp.len(), auth.auth_data.len()))
        );
        assert!(tx.signature().is_none());
        assert_eq!(tx.flex_auth(), Some(auth));
        // The RPC submission form
        assert_eq!(tx.encode_submission(), bytes(&v.submission));
        assert_eq!(
            TxEnvelope::decode_submission(&bytes(&v.submission)).unwrap(),
            tx
        );
        // Rebuilt from its parts, it hashes the same
        let rebuilt = native.tx().clone().into_flex_signed(auth.clone());
        assert_eq!(*rebuilt.hash(), v.hash);
        assert_eq!(TxEnvelope::from(rebuilt), tx);
    }
}

#[test]
fn flex_authentication_needs_a_verifier_and_checks_the_key_first() {
    for v in fixture().vectors {
        let sender = v.sender.unwrap();
        let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
        let auth = tx.flex_auth().unwrap().clone();
        assert_eq!(tx.authenticate(), Err(AuthError::VerifierRequired));
        assert!(tx.recover_signer().is_err());
        assert!(SignerRecoverable::recover_signer_unchecked(&tx).is_err());
        assert_eq!(tx.authenticate_recovered(sender), Err(AuthError::NotEcdsa));
        assert_eq!(tx.authenticate_with(&accept), Ok(sender));
        assert_eq!(
            tx.authenticate_with(&reject),
            Err(AuthError::InvalidSignature)
        );
        assert_eq!(tx.committed_sender(), Ok(sender));
        assert_eq!(
            tx.as_monad().unwrap().tx().check_flex_sender(&auth),
            Ok(sender)
        );
        // The verifier gets the scheme, the key, the signing digest and the signature
        let seen = std::cell::RefCell::new(None);
        let record = |scheme_id: u8, pp: &[u8], digest: &[u8; 32], auth_data: &[u8]| {
            *seen.borrow_mut() = Some((scheme_id, pp.to_vec(), *digest, auth_data.to_vec()));
            true
        };
        assert_eq!(tx.authenticate_with(&record), Ok(sender));
        assert_eq!(
            seen.into_inner(),
            Some((
                v.scheme,
                auth.pp.to_vec(),
                v.signing_hash.0,
                auth.auth_data.to_vec()
            ))
        );
    }
}

#[test]
fn invalid_flex_vectors_fail_at_their_stage() {
    for v in fixture().invalid {
        let sender = v.sender;
        let raw = bytes(&v.canonical);
        let decoded = TxEnvelope::decode_2718_exact(&raw);
        match v.stage.as_deref().unwrap() {
            "decode" => {
                assert!(decoded.is_err(), "{}", v.name);
                // Malformed, not an unsupported feature, so the RPC answers -32602
                assert!(
                    matches!(
                        TxEnvelope::decode_submission_with_error(&bytes(&v.submission)),
                        Err(SubmissionDecodeError::Malformed(_))
                    ),
                    "{}",
                    v.name
                );
            }
            "validation" | "authentication" => {
                let tx = decoded.unwrap();
                assert_eq!(tx.encoded_2718(), raw);
                let result = tx.authenticate_with(&accept);
                match v.name.as_str() {
                    "wrong-sender" | "system-sender" => assert!(
                        matches!(result, Err(AuthError::AddressMismatch { declared, .. })
                            if Some(declared) == sender),
                        "{}",
                        v.name
                    ),
                    // Only the real verifier can reject this one; monad-flex-auth tests it.
                    "other-chain" => assert_eq!(result.ok(), sender),
                    "inactive-scheme" => assert_eq!(result, Err(AuthError::UnknownScheme(0x03))),
                    "scheme-key-mismatch" => assert_eq!(
                        result,
                        Err(AuthError::InvalidAuthLength { scheme_id: 0x02 })
                    ),
                    other => panic!("unexpected vector {other}"),
                }
            }
            other => panic!("unknown stage {other}"),
        }
    }
}

#[test]
fn rejects_malformed_flex_auth_features() {
    let base = bytes(&fixture().vectors[0].canonical);
    let tx = TxEnvelope::decode_2718_exact(&base).unwrap();
    let auth = tx.flex_auth().unwrap().clone();
    let scheme = alloy_rlp::encode(auth.scheme_id);
    let pp = alloy_rlp::encode(&auth.pp);
    let sig = alloy_rlp::encode(&auth.auth_data);
    let entry = |key: u8, value: &[u8]| list(&[&[key][..], value].concat());
    // nonce, gas limit, call, fees, FLEX_AUTH, SENDER
    let with_value = |value: Vec<u8>| {
        change_features(&base, |features| {
            assert_eq!(features.len(), 6);
            features[4] = entry(0x0b, &value);
        })
    };
    assert_eq!(
        with_value(list(&[scheme.clone(), pp.clone(), sig.clone()].concat())),
        base
    );
    // Exactly the scheme, the key and the signature, each of its type
    for value in [
        list(&[]),
        list(&[scheme.clone(), pp.clone()].concat()),
        list(&[scheme.clone(), pp.clone(), sig.clone(), vec![0x80]].concat()),
        list(&[vec![0x81, 0x01], pp.clone(), sig.clone()].concat()),
        list(&[alloy_rlp::encode(256u16), pp.clone(), sig.clone()].concat()),
        list(&[list(&scheme), pp.clone(), sig.clone()].concat()),
        list(&[scheme.clone(), list(&pp), sig.clone()].concat()),
        list(&[scheme.clone(), pp.clone(), list(&sig)].concat()),
        pp.clone(),
    ] {
        assert!(TxEnvelope::decode_2718_exact(&with_value(value)).is_err());
    }
    // FLEX_AUTH follows the fees and precedes SENDER
    for swap in [3, 4] {
        let raw = change_features(&base, |features| features.swap(swap, swap + 1));
        assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
    }
    // One authentication: neither, both, or FLEX_AUTH without SENDER fails
    let neither = change_features(&base, |features| {
        features.remove(4);
    });
    let without_sender = change_features(&base, |features| {
        features.pop();
    });
    let both = change_features(&base, |features| {
        features.insert(3, entry(0x06, &list(&[0x80, 0x01, 0x01])));
    });
    for raw in [neither, without_sender, both] {
        assert!(TxEnvelope::decode_2718_exact(&raw).is_err());
    }
    // Any scheme and lengths decode; authentication judges them
    for (value, error) in [
        (
            list(&[vec![0x80], pp, sig.clone()].concat()),
            AuthError::UnknownScheme(0),
        ),
        (
            list(&[scheme, alloy_rlp::encode(&[1u8; 63][..]), sig].concat()),
            AuthError::InvalidAuthLength { scheme_id: 1 },
        ),
    ] {
        let tx = TxEnvelope::decode_2718_exact(&with_value(value)).unwrap();
        assert_eq!(tx.authenticate_with(&accept), Err(error));
    }
}

#[test]
fn rpc_objects_show_flex_transactions_as_projections() {
    for v in fixture().vectors {
        let sender = v.sender.unwrap();
        let tx = TxEnvelope::decode_2718_exact(&bytes(&v.canonical)).unwrap();
        let rpc = rpc::Transaction {
            inner: Recovered::new_unchecked(tx.clone(), sender),
            ..Default::default()
        };
        let json = serde_json::to_value(&rpc).unwrap();
        assert_eq!(json["type"], "0x40");
        assert_eq!(json["from"], serde_json::json!(sender));
        assert_eq!(json["hash"], serde_json::json!(v.hash));
        // The eth namespace shows v, r, s and yParity as zero, and no key or signature
        for key in ["r", "s", "yParity", "v"] {
            if let Some(value) = json.get(key) {
                assert_eq!(value, "0x0", "{key}");
            }
        }
        for key in ["pp", "authData", "auth_data", "sender", "flexAuth"] {
            assert!(json.get(key).is_none(), "{key}");
        }
        // Decoding gives the projection: the claimed hash, and SENDER from `from`
        let decoded: rpc::Transaction = serde_json::from_value(json.clone()).unwrap();
        let projected = decoded.inner.inner();
        assert_eq!(*projected.hash(), v.hash);
        let native = projected.as_monad().unwrap();
        assert_eq!(native.signature(), &MonadAuth::Projected);
        assert_eq!(native.tx(), tx.as_monad().unwrap().tx());
        assert_eq!(
            projected.authenticate_with(&accept),
            Err(AuthError::MissingAuthData)
        );
        assert_eq!(projected.authenticate(), Err(AuthError::MissingAuthData));
        assert_eq!(projected.committed_sender(), Ok(sender));
        assert_eq!(projected.signature_hash(), B256::ZERO);
        // It serializes back to the same object, but has no canonical encoding
        assert_eq!(serde_json::to_value(&decoded).unwrap(), json);
        assert!(TxEnvelope::decode_2718_exact(&projected.encoded_2718()).is_err());
        // Without `from` it has no sender, so it does not decode
        let mut bare = json.clone();
        bare.as_object_mut().unwrap().remove("from");
        assert!(serde_json::from_value::<TxEnvelope>(bare).is_err());
        // With a set parity it reads as ECDSA, so the claimed hash must match its encoding
        let mut odd = json.clone();
        odd["v"] = serde_json::json!("0x1");
        odd["yParity"] = serde_json::json!("0x1");
        assert!(serde_json::from_value::<rpc::Transaction>(odd).is_err());
        // A `v` that disagrees with `yParity`, or a legacy `v`, is no projection either
        for (v, y_parity) in [("0x1", Some("0x0")), ("0x1b", None)] {
            let mut forged = json.clone();
            forged["v"] = serde_json::json!(v);
            match y_parity {
                Some(y_parity) => forged["yParity"] = serde_json::json!(y_parity),
                None => {
                    forged.as_object_mut().unwrap().remove("yParity");
                }
            }
            assert!(
                serde_json::from_value::<rpc::Transaction>(forged).is_err(),
                "v {v}, yParity {y_parity:?}"
            );
        }
    }
}

#[test]
fn monad_auth_json_marks_zero_signatures_as_projected() {
    let zero: MonadAuth = serde_json::from_value(serde_json::json!({
        "r": "0x0", "s": "0x0", "yParity": "0x0"
    }))
    .unwrap();
    assert_eq!(zero, MonadAuth::Projected);
    // Only an all-zero signature is a projection: a set parity makes it ECDSA
    let odd: MonadAuth = serde_json::from_value(serde_json::json!({
        "r": "0x0", "s": "0x0", "v": "0x1", "yParity": "0x1"
    }))
    .unwrap();
    assert_eq!(
        odd,
        MonadAuth::Ecdsa(Signature::new(U256::ZERO, U256::ZERO, true))
    );
    // The parity may come from `v` alone, and a signature keeps both values
    let v_only: MonadAuth =
        serde_json::from_value(serde_json::json!({"r": "0x0", "s": "0x0", "v": "0x0"})).unwrap();
    assert_eq!(v_only, MonadAuth::Projected);
    let ecdsa: MonadAuth = serde_json::from_value(serde_json::json!({
        "r": "0x1", "s": "0x2", "v": "0x1", "yParity": "0x1"
    }))
    .unwrap();
    assert_eq!(
        ecdsa,
        MonadAuth::Ecdsa(Signature::new(U256::from(1), U256::from(2), true))
    );
    // A disagreeing pair, a legacy or EIP-155 `v` and a missing parity are errors, rather than
    // projections that skip the hash check
    for fields in [
        serde_json::json!({"r": "0x0", "s": "0x0", "yParity": "0x0", "v": "0x1"}),
        serde_json::json!({"r": "0x0", "s": "0x0", "yParity": "0x1", "v": "0x0"}),
        serde_json::json!({"r": "0x0", "s": "0x0", "v": "0x1b"}),
        serde_json::json!({"r": "0x0", "s": "0x0", "v": "0x9e"}),
        serde_json::json!({"r": "0x0", "s": "0x0", "yParity": "0x2"}),
        serde_json::json!({"r": "0x0", "s": "0x0"}),
    ] {
        assert!(
            serde_json::from_value::<MonadAuth>(fields.clone()).is_err(),
            "{fields}"
        );
    }
    let flex = MonadAuth::Flex(FlexAuth {
        scheme_id: flex::ML_DSA_65,
        ..Default::default()
    });
    assert_eq!(
        serde_json::to_value(&flex).unwrap(),
        serde_json::to_value(&MonadAuth::Projected).unwrap()
    );
}
