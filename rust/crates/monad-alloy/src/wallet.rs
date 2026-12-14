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

use std::sync::Arc;

use alloy_network::{EthereumWallet, NetworkWallet, TxSigner};
use alloy_primitives::{map::AddressHashMap, Address, Bytes, Signature, B256};
use async_trait::async_trait;
use monad_transaction::{flex, FlexAuth, TxEnvelope, TxMonad, TypedTransaction};

use crate::MonadNetwork;

/// A key that signs FLEX_AUTH digests.
///
/// The key controls the address `keccak256(scheme_id ‖ pp)[12:]`. A [`MonadWallet`] signs
/// universal transactions (0x40) from that address with it: the signature covers
/// [`TxMonad::flex_signature_hash`], the transaction's canonical encoding with SENDER set to the
/// address and the signature left empty. With the `post-quantum` feature, `MlDsa65Signer` and
/// `SlhDsaSha2128sSigner` implement it for the Level 1 schemes.
#[async_trait]
pub trait FlexSigner: Send + Sync {
    /// The FLEX_AUTH scheme, such as [`flex::ML_DSA_65`].
    fn scheme_id(&self) -> u8;

    /// The public parameters `pp`: the scheme's encoded public key.
    fn public_key(&self) -> &[u8];

    /// The address the key controls.
    fn address(&self) -> Address {
        flex::address(self.scheme_id(), self.public_key())
    }

    /// Sign a 32-byte FLEX_AUTH digest in the scheme's pure mode with an empty context, and
    /// return the signature, which becomes `auth_data`.
    ///
    /// # Security
    ///
    /// The empty context is reserved for transaction digests, from
    /// [`TxMonad::flex_signature_hash`]. Never sign a digest that a caller supplies, such as a
    /// message hash for an off-chain signature: it could be a transaction digest, and the
    /// signature would authorize that transaction. Any other signature made with the same key needs
    /// a non-empty, purpose-specific context, which this method does not take.
    async fn sign_digest(&self, digest: &B256) -> alloy_signer::Result<Bytes>;
}

/// A [`MonadNetwork`] wallet holding ECDSA keys, as [`EthereumWallet`] does, and FLEX_AUTH keys.
///
/// A FLEX_AUTH key signs only universal transactions (0x40). The wallet sets their SENDER to the
/// key's address, then attaches the scheme, the key and the signature as FLEX_AUTH. Any other
/// sender signs with ECDSA.
#[derive(Clone, Default)]
pub struct MonadWallet {
    default: Address,
    ecdsa: EthereumWallet,
    flex: AddressHashMap<Arc<dyn FlexSigner>>,
}

impl std::fmt::Debug for MonadWallet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MonadWallet")
            .field("default_signer", &self.default)
            .field("ecdsa", &self.ecdsa)
            .field("flex_credentials", &self.flex.len())
            .finish()
    }
}

impl From<EthereumWallet> for MonadWallet {
    fn from(ecdsa: EthereumWallet) -> Self {
        Self {
            default: NetworkWallet::<MonadNetwork>::default_signer_address(&ecdsa),
            ecdsa,
            flex: AddressHashMap::default(),
        }
    }
}

impl MonadWallet {
    /// A wallet whose default signer is `signer`, a FLEX_AUTH key.
    pub fn from_flex_signer(signer: impl FlexSigner + 'static) -> Self {
        let mut wallet = Self::default();
        wallet.register_default_flex_signer(signer);
        wallet
    }

    /// Add a FLEX_AUTH key, which signs for requests and transactions from its address.
    pub fn register_flex_signer(&mut self, signer: impl FlexSigner + 'static) {
        self.flex.insert(signer.address(), Arc::new(signer));
    }

    /// Add a FLEX_AUTH key and make it the default signer.
    pub fn register_default_flex_signer(&mut self, signer: impl FlexSigner + 'static) {
        self.default = signer.address();
        self.register_flex_signer(signer);
    }

    /// Add an ECDSA key, which signs for requests and transactions from its address.
    pub fn register_signer<S>(&mut self, signer: S)
    where
        S: TxSigner<Signature> + Send + Sync + 'static,
    {
        self.ecdsa.register_signer(signer);
    }

    /// Add an ECDSA key and make it the default signer.
    pub fn register_default_signer<S>(&mut self, signer: S)
    where
        S: TxSigner<Signature> + Send + Sync + 'static,
    {
        self.default = signer.address();
        self.ecdsa.register_signer(signer);
    }

    /// Make the key for `address`, ECDSA or FLEX_AUTH, the default signer. Fails if the wallet
    /// holds no key for it.
    pub fn set_default_signer(&mut self, address: Address) -> alloy_signer::Result<()> {
        if !NetworkWallet::<MonadNetwork>::has_signer_for(self, &address) {
            return Err(alloy_signer::Error::message(format!(
                "{address} is not a registered signer"
            )));
        }
        self.default = address;
        Ok(())
    }

    /// The FLEX_AUTH key for `address`, if the wallet holds one.
    pub fn flex_signer(&self, address: &Address) -> Option<Arc<dyn FlexSigner>> {
        self.flex.get(address).cloned()
    }
}

impl NetworkWallet<MonadNetwork> for MonadWallet {
    fn default_signer_address(&self) -> Address {
        self.default
    }

    fn has_signer_for(&self, address: &Address) -> bool {
        self.flex.contains_key(address)
            || NetworkWallet::<MonadNetwork>::has_signer_for(&self.ecdsa, address)
    }

    fn signer_addresses(&self) -> impl Iterator<Item = Address> {
        self.flex
            .keys()
            .copied()
            .chain(NetworkWallet::<MonadNetwork>::signer_addresses(&self.ecdsa))
    }

    async fn sign_transaction_from(
        &self,
        sender: Address,
        tx: TypedTransaction,
    ) -> alloy_signer::Result<TxEnvelope> {
        let Some(signer) = self.flex.get(&sender) else {
            return NetworkWallet::<MonadNetwork>::sign_transaction_from(&self.ecdsa, sender, tx)
                .await;
        };
        let TypedTransaction::Monad(tx) = tx else {
            return Err(alloy_signer::Error::message(format!(
                "{sender} signs with FLEX_AUTH, which only universal transactions (0x40) carry"
            )));
        };
        sign_flex(signer.as_ref(), tx).await
    }
}

/// Sign `tx` with FLEX_AUTH: SENDER becomes the key's address, and the scheme, the key and the
/// signature become the FLEX_AUTH feature.
async fn sign_flex(signer: &dyn FlexSigner, mut tx: TxMonad) -> alloy_signer::Result<TxEnvelope> {
    let address = signer.address();
    match tx.sender {
        Some(declared) if declared != address => {
            return Err(alloy_signer::Error::message(format!(
                "SENDER {declared} is not the FLEX_AUTH key's address {address}"
            )));
        }
        _ => tx.sender = Some(address),
    }
    let scheme_id = signer.scheme_id();
    let pp = Bytes::copy_from_slice(signer.public_key());
    let digest = tx.flex_signature_hash(scheme_id, &pp);
    let auth_data = signer.sign_digest(&digest).await?;
    let auth = FlexAuth {
        scheme_id,
        pp,
        auth_data,
    };
    // A node runs these checks before it verifies the signature: a known scheme, its key and
    // signature lengths, and SENDER as the key's address
    tx.check_flex_sender(&auth)
        .map_err(alloy_signer::Error::other)?;
    Ok(tx.into_flex_signed(auth).into())
}
