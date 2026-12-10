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

//! Runs the vectors that `category/crypto/flex_auth_test.cpp` runs from C++, to
//! show that the binding gives the same answers.

use std::path::Path;

use monad_flex_auth::{lengths, verify, Error, DIGEST_SIZE, ML_DSA_65, SLH_DSA_SHA2_128S};

struct Vector {
    scheme_id: u8,
    pp: Vec<u8>,
    digest: [u8; DIGEST_SIZE],
    auth_data: Vec<u8>,
}

impl Vector {
    fn verify(&self) -> Result<(), Error> {
        verify(self.scheme_id, &self.pp, &self.digest, &self.auth_data)
    }
}

fn load(path: &str) -> serde_json::Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../test/data")
        .join(path);
    serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap()
}

fn unhex(value: &serde_json::Value) -> Vec<u8> {
    hex::decode(value.as_str().unwrap()).unwrap()
}

fn ml_dsa_65() -> Vector {
    let doc = load("flex_auth/ml_dsa_65.json");
    Vector {
        scheme_id: ML_DSA_65,
        pp: unhex(&doc["pk"]),
        digest: unhex(&doc["digest"]).try_into().unwrap(),
        auth_data: unhex(&doc["signature"]),
    }
}

// The MIP-24 vector with a 32-byte message: public key, signature, message
fn slh_dsa_sha2_128s() -> Vector {
    let doc = load("slh_dsa/mip24_vectors.json");
    let vector = doc
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["Name"] == "valid_message_32_bytes")
        .unwrap();
    let input = unhex(&vector["Input"]);
    assert_eq!(input.len(), 32 + 7856 + 32);
    Vector {
        scheme_id: SLH_DSA_SHA2_128S,
        pp: input[..32].to_vec(),
        digest: input[32 + 7856..].try_into().unwrap(),
        auth_data: input[32..32 + 7856].to_vec(),
    }
}

#[test]
fn lengths_follow_the_schemes() {
    assert_eq!(lengths(ML_DSA_65), Some((1952, 3309)));
    assert_eq!(lengths(SLH_DSA_SHA2_128S), Some((32, 7856)));
    assert_eq!(lengths(0x00), None);
    assert_eq!(lengths(0x03), None);
}

#[test]
fn verifies_both_schemes() {
    assert_eq!(ml_dsa_65().verify(), Ok(()));
    assert_eq!(slh_dsa_sha2_128s().verify(), Ok(()));
}

#[test]
fn rejects_changed_bits() {
    for vector in [ml_dsa_65(), slh_dsa_sha2_128s()] {
        let mut changed = vector.pp.clone();
        changed[0] ^= 1;
        assert_eq!(
            verify(
                vector.scheme_id,
                &changed,
                &vector.digest,
                &vector.auth_data
            ),
            Err(Error::InvalidSignature)
        );

        let mut changed = vector.digest;
        changed[DIGEST_SIZE - 1] ^= 1;
        assert_eq!(
            verify(vector.scheme_id, &vector.pp, &changed, &vector.auth_data),
            Err(Error::InvalidSignature)
        );

        let mut changed = vector.auth_data.clone();
        let middle = changed.len() / 2;
        changed[middle] ^= 1;
        assert_eq!(
            verify(vector.scheme_id, &vector.pp, &vector.digest, &changed),
            Err(Error::InvalidSignature)
        );
    }
}

#[test]
fn checks_the_scheme_then_the_lengths() {
    let ml_dsa = ml_dsa_65();
    let slh_dsa = slh_dsa_sha2_128s();

    // An unknown scheme is reported before any length
    assert_eq!(
        verify(0x03, &[], &ml_dsa.digest, &[]),
        Err(Error::UnknownScheme)
    );

    // The other scheme's key, then a valid key with the other scheme's
    // signature
    assert_eq!(
        verify(ML_DSA_65, &slh_dsa.pp, &ml_dsa.digest, &ml_dsa.auth_data),
        Err(Error::BadPpLength)
    );
    assert_eq!(
        verify(ML_DSA_65, &ml_dsa.pp, &ml_dsa.digest, &slh_dsa.auth_data),
        Err(Error::BadAuthDataLength)
    );

    // Truncated and extended signatures
    let signature = &ml_dsa.auth_data;
    assert_eq!(
        verify(
            ML_DSA_65,
            &ml_dsa.pp,
            &ml_dsa.digest,
            &signature[..signature.len() - 1]
        ),
        Err(Error::BadAuthDataLength)
    );
    let mut extended = signature.clone();
    extended.push(0);
    assert_eq!(
        verify(ML_DSA_65, &ml_dsa.pp, &ml_dsa.digest, &extended),
        Err(Error::BadAuthDataLength)
    );
}
