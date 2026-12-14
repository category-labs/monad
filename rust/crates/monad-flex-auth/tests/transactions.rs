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

//! Authenticates the OpenSSL-signed FLEX_AUTH transactions of
//! test/data/monad_type40_flex_vectors.json through the shared verifier, the way consensus will.

use monad_flex_auth::Verifier;
use monad_transaction::{flex, AuthError, TxEnvelope};

fn fixture() -> serde_json::Value {
    serde_json::from_str(include_str!(
        "../../../../test/data/monad_type40_flex_vectors.json"
    ))
    .unwrap()
}

fn transaction(vector: &serde_json::Value) -> TxEnvelope {
    let submission = hex::decode(
        vector["submission"]
            .as_str()
            .unwrap()
            .trim_start_matches("0x"),
    )
    .unwrap();
    TxEnvelope::decode_submission(&submission).unwrap()
}

fn sender(vector: &serde_json::Value) -> String {
    vector["sender"].as_str().unwrap().to_owned()
}

#[test]
fn the_shared_verifier_authenticates_every_valid_vector() {
    for vector in fixture()["vectors"].as_array().unwrap() {
        let tx = transaction(vector);
        assert_eq!(
            tx.authenticate_with(&Verifier)
                .map(|address| format!("{address:#x}")),
            Ok(sender(vector)),
            "{}",
            vector["name"]
        );

        // A changed signature or key fails
        let native = tx.as_monad().unwrap();
        let auth = tx.flex_auth().unwrap();
        let mut signature = auth.auth_data.to_vec();
        signature[0] ^= 0x01;
        let changed = TxEnvelope::from(native.tx().clone().into_flex_signed(
            monad_transaction::FlexAuth {
                auth_data: signature.into(),
                ..auth.clone()
            },
        ));
        assert_eq!(
            changed.authenticate_with(&Verifier),
            Err(AuthError::InvalidSignature)
        );
    }
}

#[test]
fn the_shared_verifier_rejects_the_invalid_vectors() {
    for vector in fixture()["invalid"].as_array().unwrap() {
        let name = vector["name"].as_str().unwrap();
        if vector["stage"] == "decode" {
            continue;
        }
        let result = transaction(vector).authenticate_with(&Verifier);
        match name {
            "wrong-sender" | "system-sender" => {
                assert!(
                    matches!(result, Err(AuthError::AddressMismatch { .. })),
                    "{name}"
                )
            }
            "other-chain" => assert_eq!(result, Err(AuthError::InvalidSignature)),
            "inactive-scheme" => assert_eq!(result, Err(AuthError::UnknownScheme(0x03))),
            "scheme-key-mismatch" => {
                assert_eq!(
                    result,
                    Err(AuthError::InvalidAuthLength { scheme_id: 0x02 })
                )
            }
            other => panic!("unexpected vector {other}"),
        }
    }
}

#[test]
fn rust_and_the_verifier_agree_on_every_scheme_length() {
    for scheme_id in 0..=u8::MAX {
        assert_eq!(
            monad_flex_auth::lengths(scheme_id),
            flex::scheme_lengths(scheme_id),
            "scheme 0x{scheme_id:02x}"
        );
    }
}
