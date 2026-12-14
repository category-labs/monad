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

//! The Level 1 keys against execution's vectors, which OpenSSL generated from fixed seeds with
//! deterministic signing (`scripts/fixtures/generate-flex-auth-vectors.py`) and which the shared
//! C++ verifier accepts.

#![cfg(feature = "post-quantum")]

use alloy_eips::{Decodable2718, Encodable2718};
use alloy_network::NetworkWallet;
use alloy_primitives::{hex, Address, B256};
use monad_alloy::{
    FlexSigner, MlDsa65Signer, MonadAuth, MonadNetwork, MonadWallet, SlhDsaSha2128sSigner,
    TxEnvelope, TxMonad,
};
use monad_transaction::{flex, FlexAuth};

const ML_DSA_65_SEED: [u8; 32] = [0x11; 32];
const SLH_DSA_SHA2_128S_SEED: [u8; 48] = [0x22; 48];

struct Vector {
    name: String,
    tx: TxEnvelope,
    sender: Address,
    signing_hash: B256,
}

impl Vector {
    fn flex_auth(&self) -> &FlexAuth {
        self.tx.as_monad().unwrap().signature().as_flex().unwrap()
    }

    /// The transaction as a wallet receives it: without SENDER or a signature.
    fn unsigned(&self) -> TxMonad {
        TxMonad {
            sender: None,
            ..self.tx.as_monad().unwrap().tx().clone()
        }
    }
}

fn vectors(scheme_id: u8) -> Vec<Vector> {
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../test/data/monad_type40_flex_vectors.json"
    ))
    .unwrap();
    let field = |v: &serde_json::Value, key: &str| v[key].as_str().unwrap().to_string();
    fixture["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| Vector {
            name: field(v, "name"),
            tx: TxEnvelope::decode_2718_exact(&hex::decode(field(v, "canonical")).unwrap())
                .unwrap(),
            sender: field(v, "sender").parse().unwrap(),
            signing_hash: field(v, "signingHash").parse().unwrap(),
        })
        .filter(|v| v.flex_auth().scheme_id == scheme_id)
        .collect()
}

fn ml_dsa_65_verifies(pp: &[u8], digest: &B256, signature: &[u8]) -> bool {
    aws_lc_rs::signature::UnparsedPublicKey::new(&aws_lc_rs::signature::ML_DSA_65, pp)
        .verify(digest.as_slice(), signature)
        .is_ok()
}

fn slh_dsa_verifies(pp: &[u8], digest: &B256, signature: &[u8]) -> bool {
    let key = slh_dsa::VerifyingKey::<slh_dsa::Sha2_128s>::try_from(pp).unwrap();
    let Ok(signature) = slh_dsa::Signature::<slh_dsa::Sha2_128s>::try_from(signature) else {
        return false;
    };
    key.try_verify_with_context(digest.as_slice(), &[], &signature)
        .is_ok()
}

#[tokio::test]
async fn ml_dsa_65_keys_match_execution_vectors() {
    let signer = MlDsa65Signer::from_seed(&ML_DSA_65_SEED).unwrap();
    let vectors = vectors(flex::ML_DSA_65);
    assert!(!vectors.is_empty());
    for vector in &vectors {
        assert_eq!(
            signer.public_key(),
            vector.flex_auth().pp.as_ref(),
            "{}",
            vector.name
        );
        assert_eq!(signer.address(), vector.sender, "{}", vector.name);
    }

    // Hedged signing gives a new valid signature each time
    let digest = vectors[0].signing_hash;
    let first = signer.sign_digest(&digest).await.unwrap();
    let second = signer.sign_digest(&digest).await.unwrap();
    assert_eq!(first.len(), 3309);
    assert_ne!(first, second);
    for signature in [&first, &second] {
        assert!(ml_dsa_65_verifies(signer.public_key(), &digest, signature));
    }
    assert!(!ml_dsa_65_verifies(
        signer.public_key(),
        &B256::ZERO,
        &first
    ));

    // A random key has its own address
    let random = MlDsa65Signer::random().unwrap();
    assert_ne!(random.address(), signer.address());
    assert_eq!(random.public_key().len(), 1952);
}

#[tokio::test]
async fn slh_dsa_keys_reproduce_execution_vectors() {
    let signer = SlhDsaSha2128sSigner::from_seed(&SLH_DSA_SHA2_128S_SEED).deterministic();
    let vectors = vectors(flex::SLH_DSA_SHA2_128S);
    assert!(!vectors.is_empty());
    for vector in &vectors {
        assert_eq!(
            signer.public_key(),
            vector.flex_auth().pp.as_ref(),
            "{}",
            vector.name
        );
        assert_eq!(signer.address(), vector.sender, "{}", vector.name);
    }

    // Deterministic signing reproduces OpenSSL's signature byte for byte
    let vector = &vectors[0];
    let deterministic = signer.sign_digest(&vector.signing_hash).await.unwrap();
    assert_eq!(deterministic, vector.flex_auth().auth_data);

    // Hedged signing, the default, gives a different signature that also verifies
    let hedged_signer = SlhDsaSha2128sSigner::from_seed(&SLH_DSA_SHA2_128S_SEED);
    let hedged = hedged_signer
        .sign_digest(&vector.signing_hash)
        .await
        .unwrap();
    assert_eq!(hedged.len(), 7856);
    assert_ne!(hedged, deterministic);
    for signature in [&hedged, &deterministic] {
        assert!(slh_dsa_verifies(
            signer.public_key(),
            &vector.signing_hash,
            signature
        ));
    }
    assert!(!slh_dsa_verifies(signer.public_key(), &B256::ZERO, &hedged));
}

#[tokio::test]
async fn slh_dsa_seed_layout_matches_openssl() {
    // The vectors' seed repeats one byte, which hides the order of SK.seed, SK.prf and PK.seed.
    // OpenSSL 3.5 derived these from the seed 0x00..0x2f (`genpkey -pkeyopt hexseed:`) and signed
    // 32 bytes of 0xab with `pkeyutl -sign -rawin -pkeyopt deterministic:1`.
    let seed: [u8; 48] = std::array::from_fn(|i| i as u8);
    let signer = SlhDsaSha2128sSigner::from_seed(&seed).deterministic();
    assert_eq!(
        signer.public_key(),
        hex::decode("202122232425262728292a2b2c2d2e2f990ce6298792b128846a8e4a3a68954c").unwrap()
    );
    // The randomizer at the start depends on SK.prf, the hypertree signature at the end on SK.seed
    let signature = signer.sign_digest(&B256::repeat_byte(0xab)).await.unwrap();
    assert_eq!(
        signature[..32],
        hex::decode("101122c01f09a59a291e4ae7c22b0f6dc9f34e93069927797b2f04074d2aaec6").unwrap()
    );
    assert_eq!(
        signature[signature.len() - 32..],
        hex::decode("2aeff4a9ab8f094c01d27187f4f2a2a3d85cba63005d940ed910057898ff8ba7").unwrap()
    );
}

#[tokio::test]
async fn wallet_rebuilds_execution_vectors() {
    // SLH-DSA signs deterministically here, so the wallet reproduces the vector's bytes
    let slh_dsa = vectors(flex::SLH_DSA_SHA2_128S);
    let wallet = MonadWallet::from_flex_signer(
        SlhDsaSha2128sSigner::from_seed(&SLH_DSA_SHA2_128S_SEED).deterministic(),
    );
    let vector = &slh_dsa[0];
    let signed = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, vector.unsigned().into())
        .await
        .unwrap();
    assert_eq!(
        signed.encoded_2718(),
        vector.tx.encoded_2718(),
        "{}",
        vector.name
    );
    assert_eq!(signed.tx_hash(), vector.tx.tx_hash());

    // ML-DSA-65 signing is hedged: everything but the signature matches, and the signature
    // verifies over the vector's signing digest
    let ml_dsa = vectors(flex::ML_DSA_65);
    let wallet = MonadWallet::from_flex_signer(MlDsa65Signer::from_seed(&ML_DSA_65_SEED).unwrap());
    for vector in &ml_dsa {
        let signed =
            NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, vector.unsigned().into())
                .await
                .unwrap();
        let native = signed.as_monad().unwrap();
        assert_eq!(
            native.tx(),
            vector.tx.as_monad().unwrap().tx(),
            "{}",
            vector.name
        );
        let MonadAuth::Flex(flex_auth) = native.signature() else {
            panic!("{}: expected FLEX_AUTH", vector.name);
        };
        assert_eq!(flex_auth.scheme_id, flex::ML_DSA_65);
        assert_eq!(flex_auth.pp, vector.flex_auth().pp);
        assert!(ml_dsa_65_verifies(
            &flex_auth.pp,
            &vector.signing_hash,
            &flex_auth.auth_data
        ));
        assert_eq!(
            native
                .tx()
                .flex_signature_hash(flex_auth.scheme_id, &flex_auth.pp),
            vector.signing_hash
        );
    }
}

#[test]
fn signers_debug_shows_the_address_and_no_secret() {
    let ml_dsa = MlDsa65Signer::from_seed(&ML_DSA_65_SEED).unwrap();
    let debug = format!("{ml_dsa:?}");
    assert!(
        debug.contains(&format!("{:?}", ml_dsa.address())),
        "{debug}"
    );
    assert!(!debug.contains(&hex::encode(ML_DSA_65_SEED)), "{debug}");

    let slh_dsa = SlhDsaSha2128sSigner::from_seed(&SLH_DSA_SHA2_128S_SEED);
    let debug = format!("{slh_dsa:?}");
    assert!(
        debug.contains(&format!("{:?}", slh_dsa.address())),
        "{debug}"
    );
    assert!(
        !debug.contains(&hex::encode(&SLH_DSA_SHA2_128S_SEED[..16])),
        "{debug}"
    );
}
