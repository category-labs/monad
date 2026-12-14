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

//! FLEX_AUTH keys for the flexible authentication Level 1 schemes: ML-DSA-65 through aws-lc and
//! SLH-DSA-SHA2-128s through RustCrypto's `slh-dsa`.

use std::sync::Arc;

use alloy_primitives::{Bytes, B256};
use async_trait::async_trait;
use aws_lc_rs::signature::{KeyPair, PqdsaKeyPair, ML_DSA_65_SIGNING};
use monad_transaction::flex;
use slh_dsa::{Sha2_128s, SigningKey};
use zeroize::Zeroizing;

use crate::FlexSigner;

/// An ML-DSA-65 (FIPS 204) key, through aws-lc.
///
/// Signing is hedged: aws-lc mixes fresh randomness into every signature, so two signatures of
/// one digest differ, and both verify. It signs transaction digests only: see
/// [`FlexSigner::sign_digest`].
pub struct MlDsa65Signer {
    key: PqdsaKeyPair,
}

impl MlDsa65Signer {
    /// A new key from the system's random source.
    pub fn random() -> alloy_signer::Result<Self> {
        let key = PqdsaKeyPair::generate(&ML_DSA_65_SIGNING)
            .map_err(|_| alloy_signer::Error::message("ML-DSA-65 key generation failed"))?;
        Ok(Self { key })
    }

    /// The key FIPS 204 derives from a 32-byte seed. The seed is the root secret: anyone holding
    /// it can sign for the key's address. The signer keeps no copy, so zeroize the caller's seed
    /// once it is no longer needed, for example by holding it in `zeroize::Zeroizing`.
    pub fn from_seed(seed: &[u8; 32]) -> alloy_signer::Result<Self> {
        let key = PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, seed)
            .map_err(|error| alloy_signer::Error::message(format!("ML-DSA-65 seed: {error}")))?;
        Ok(Self { key })
    }
}

impl std::fmt::Debug for MlDsa65Signer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MlDsa65Signer")
            .field("address", &self.address())
            .finish_non_exhaustive()
    }
}

#[async_trait]
impl FlexSigner for MlDsa65Signer {
    fn scheme_id(&self) -> u8 {
        flex::ML_DSA_65
    }

    fn public_key(&self) -> &[u8] {
        self.key.public_key().as_ref()
    }

    async fn sign_digest(&self, digest: &B256) -> alloy_signer::Result<Bytes> {
        let mut signature = vec![0; ML_DSA_65_SIGNING.signature_len()];
        let length = self
            .key
            .sign(digest.as_slice(), &mut signature)
            .map_err(|_| alloy_signer::Error::message("ML-DSA-65 signing failed"))?;
        signature.truncate(length);
        Ok(signature.into())
    }
}

/// An SLH-DSA-SHA2-128s (FIPS 205) key, through RustCrypto's `slh-dsa`.
///
/// Signing is hedged: each signature takes a fresh randomizer from aws-lc's random source, unless
/// the key is [`Self::deterministic`]. A signature takes hundreds of milliseconds of computation,
/// which runs on a thread of its own, so it does not stall the caller's async runtime. It signs
/// transaction digests only: see [`FlexSigner::sign_digest`].
pub struct SlhDsaSha2128sSigner {
    key: Arc<SigningKey<Sha2_128s>>,
    public_key: Bytes,
    deterministic: bool,
}

impl SlhDsaSha2128sSigner {
    /// A new key from the system's random source.
    pub fn random() -> alloy_signer::Result<Self> {
        let mut seed = Zeroizing::new([0u8; 48]);
        aws_lc_rs::rand::fill(seed.as_mut())
            .map_err(|_| alloy_signer::Error::message("random source unavailable"))?;
        Ok(Self::from_seed(&seed))
    }

    /// The key FIPS 205 derives from a 48-byte seed: `SK.seed ‖ SK.prf ‖ PK.seed`, as OpenSSL's
    /// `hexseed` takes it. The seed is the root secret: anyone holding it can sign for the key's
    /// address. The signer keeps the secret halves in its key, which zeroizes them on drop, but not
    /// the caller's seed: zeroize it once it is no longer needed.
    pub fn from_seed(seed: &[u8; 48]) -> Self {
        let (sk_seed, rest) = seed.split_at(16);
        let (sk_prf, pk_seed) = rest.split_at(16);
        let key = SigningKey::<Sha2_128s>::slh_keygen_internal(sk_seed, sk_prf, pk_seed);
        let public_key = Bytes::copy_from_slice(key.as_ref().to_bytes().as_slice());
        Self {
            key: Arc::new(key),
            public_key,
            deterministic: false,
        }
    }

    /// Sign with FIPS 205's deterministic variant, which uses `PK.seed` as the randomizer, so a
    /// key always gives the same signature for a digest. The default hedged signing also resists
    /// fault and side-channel attacks; this suits reproducible test vectors.
    pub fn deterministic(mut self) -> Self {
        self.deterministic = true;
        self
    }
}

impl std::fmt::Debug for SlhDsaSha2128sSigner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SlhDsaSha2128sSigner")
            .field("address", &self.address())
            .field("deterministic", &self.deterministic)
            .finish_non_exhaustive()
    }
}

#[async_trait]
impl FlexSigner for SlhDsaSha2128sSigner {
    fn scheme_id(&self) -> u8 {
        flex::SLH_DSA_SHA2_128S
    }

    fn public_key(&self) -> &[u8] {
        &self.public_key
    }

    async fn sign_digest(&self, digest: &B256) -> alloy_signer::Result<Bytes> {
        let mut randomizer = Zeroizing::new([0u8; 16]);
        if !self.deterministic {
            aws_lc_rs::rand::fill(randomizer.as_mut())
                .map_err(|_| alloy_signer::Error::message("random source unavailable"))?;
        }
        let (key, digest, deterministic) = (self.key.clone(), *digest, self.deterministic);
        let (sender, receiver) = futures::channel::oneshot::channel();
        std::thread::Builder::new()
            .name("slh-dsa-sign".into())
            .spawn(move || {
                let opt_rand = (!deterministic).then_some(&randomizer[..]);
                let signature = key
                    .try_sign_with_context(digest.as_slice(), &[], opt_rand)
                    .map(|signature| Bytes::copy_from_slice(signature.to_bytes().as_slice()));
                // Fails only if the caller stopped waiting
                let _ = sender.send(signature);
            })
            .map_err(alloy_signer::Error::other)?;
        receiver
            .await
            .map_err(|_| alloy_signer::Error::message("SLH-DSA-SHA2-128s signing thread stopped"))?
            .map_err(|_| alloy_signer::Error::message("SLH-DSA-SHA2-128s signing failed"))
    }
}
