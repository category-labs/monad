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

//! `MonadWallet` with a stand-in FLEX_AUTH key. `tests/post_quantum.rs` covers the real keys.

use alloy_consensus::{SignableTransaction, TxEip1559};
use alloy_eips::{Decodable2718, Encodable2718};
use alloy_network::{EthereumWallet, NetworkWallet};
use alloy_primitives::{Address, Bytes, TxKind, B256};
use alloy_signer::SignerSync;
use alloy_signer_local::PrivateKeySigner;
use async_trait::async_trait;
use monad_alloy::{FlexSigner, MonadAuth, MonadNetwork, MonadWallet, TxEnvelope, TxMonad};
use monad_transaction::{flex, TypedTransaction, MONAD_DEVNET_CHAIN_ID};

/// A key whose signature is its digest repeated to the scheme's length. Any change to the signed
/// transaction breaks it, which [`verifier`] checks.
struct PlaceholderSigner {
    scheme_id: u8,
    pp: Bytes,
}

impl PlaceholderSigner {
    fn new(scheme_id: u8, key: u8) -> Self {
        let (pp_length, _) = flex::scheme_lengths(scheme_id).unwrap();
        Self {
            scheme_id,
            pp: vec![key; pp_length].into(),
        }
    }
}

fn placeholder_signature(scheme_id: u8, digest: &[u8; 32]) -> Bytes {
    let (_, length) = flex::scheme_lengths(scheme_id).unwrap();
    digest.iter().copied().cycle().take(length).collect()
}

#[async_trait]
impl FlexSigner for PlaceholderSigner {
    fn scheme_id(&self) -> u8 {
        self.scheme_id
    }

    fn public_key(&self) -> &[u8] {
        &self.pp
    }

    async fn sign_digest(&self, digest: &B256) -> alloy_signer::Result<Bytes> {
        Ok(placeholder_signature(self.scheme_id, &digest.0))
    }
}

fn verifier(scheme_id: u8, _: &[u8], digest: &[u8; 32], auth_data: &[u8]) -> bool {
    auth_data == placeholder_signature(scheme_id, digest).as_ref()
}

fn native() -> TxMonad {
    TxMonad {
        chain_id: MONAD_DEVNET_CHAIN_ID,
        nonce: 3,
        gas_limit: 21_000,
        max_fee_per_gas: 200_000_000_000,
        max_priority_fee_per_gas: 2_000_000_000,
        to: TxKind::Call(Address::repeat_byte(0x11)),
        ..Default::default()
    }
}

#[tokio::test]
async fn flex_keys_sign_native_transactions_from_their_address() {
    for scheme_id in [flex::ML_DSA_65, flex::SLH_DSA_SHA2_128S] {
        let signer = PlaceholderSigner::new(scheme_id, 7);
        let address = signer.address();
        assert_eq!(address, flex::address(scheme_id, &signer.pp));
        let wallet = MonadWallet::from_flex_signer(signer);
        assert_eq!(
            NetworkWallet::<MonadNetwork>::default_signer_address(&wallet),
            address
        );

        let signed = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, native().into())
            .await
            .unwrap();
        let native_tx = signed.as_monad().unwrap();
        assert_eq!(native_tx.tx().sender, Some(address));
        let MonadAuth::Flex(flex_auth) = native_tx.signature() else {
            panic!("expected FLEX_AUTH");
        };
        assert_eq!(flex_auth.scheme_id, scheme_id);
        assert_eq!(flex_auth.pp, vec![7; flex_auth.pp.len()]);
        // The signature covers the transaction with SENDER, and the bytes decode back to it
        assert_eq!(signed.authenticate_with(&verifier), Ok(address));
        let decoded = TxEnvelope::decode_2718_exact(&signed.encoded_2718()).unwrap();
        assert_eq!(decoded, signed);

        // A transaction that already declares the key's address signs the same way
        let declared = TxMonad {
            sender: Some(address),
            ..native()
        };
        let again = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, declared.into())
            .await
            .unwrap();
        assert_eq!(again, signed);
    }
}

#[tokio::test]
async fn flex_keys_refuse_other_types_and_other_senders() {
    let wallet = MonadWallet::from_flex_signer(PlaceholderSigner::new(flex::ML_DSA_65, 1));
    let ethereum = TxEip1559 {
        chain_id: MONAD_DEVNET_CHAIN_ID,
        gas_limit: 21_000,
        to: TxKind::Call(Address::repeat_byte(0x11)),
        ..Default::default()
    };
    let error = NetworkWallet::<MonadNetwork>::sign_transaction(
        &wallet,
        TypedTransaction::Ethereum(ethereum.into()),
    )
    .await
    .unwrap_err();
    assert!(
        error.to_string().contains("universal transactions"),
        "{error}"
    );

    let foreign = TxMonad {
        sender: Some(Address::repeat_byte(0x22)),
        ..native()
    };
    let error = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, foreign.into())
        .await
        .unwrap_err();
    assert!(error.to_string().contains("SENDER"), "{error}");
}

#[tokio::test]
async fn ecdsa_keys_sign_as_an_ethereum_wallet_does() {
    let ecdsa = PrivateKeySigner::from_bytes(&B256::with_last_byte(1)).unwrap();
    let ecdsa_address = ecdsa.address();
    let mut wallet = MonadWallet::from(EthereumWallet::from(ecdsa.clone()));
    let flex_signer = PlaceholderSigner::new(flex::SLH_DSA_SHA2_128S, 9);
    let flex_address = flex_signer.address();
    wallet.register_flex_signer(flex_signer);

    // The ECDSA key stays the default; both keys sign for their own addresses
    assert_eq!(
        NetworkWallet::<MonadNetwork>::default_signer_address(&wallet),
        ecdsa_address
    );
    for address in [ecdsa_address, flex_address] {
        assert!(NetworkWallet::<MonadNetwork>::has_signer_for(
            &wallet, &address
        ));
    }
    let mut addresses: Vec<_> = NetworkWallet::<MonadNetwork>::signer_addresses(&wallet).collect();
    addresses.sort();
    let mut expected = vec![ecdsa_address, flex_address];
    expected.sort();
    assert_eq!(addresses, expected);
    assert!(wallet.flex_signer(&flex_address).is_some());
    assert!(wallet.flex_signer(&ecdsa_address).is_none());

    let signed = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, native().into())
        .await
        .unwrap();
    let tx = TypedTransaction::from(native());
    let signature = ecdsa.sign_hash_sync(&tx.signature_hash()).unwrap();
    assert_eq!(signed, TxEnvelope::from(tx.into_signed(signature)));
    assert_eq!(signed.authenticate(), Ok(ecdsa_address));

    let flex_signed = NetworkWallet::<MonadNetwork>::sign_transaction_from(
        &wallet,
        flex_address,
        native().into(),
    )
    .await
    .unwrap();
    assert_eq!(flex_signed.authenticate_with(&verifier), Ok(flex_address));

    // An address without a key is refused
    let unknown = NetworkWallet::<MonadNetwork>::sign_transaction_from(
        &wallet,
        Address::repeat_byte(0x33),
        native().into(),
    )
    .await;
    assert!(unknown.is_err());
}

#[tokio::test]
async fn default_signer_switches_between_key_kinds() {
    let ecdsa = PrivateKeySigner::from_bytes(&B256::with_last_byte(1)).unwrap();
    let other_ecdsa = PrivateKeySigner::from_bytes(&B256::with_last_byte(2)).unwrap();
    let flex_signer = PlaceholderSigner::new(flex::ML_DSA_65, 4);
    let flex_address = flex_signer.address();
    let default =
        |wallet: &MonadWallet| NetworkWallet::<MonadNetwork>::default_signer_address(wallet);

    let mut wallet = MonadWallet::from(EthereumWallet::from(ecdsa.clone()));
    assert_eq!(default(&wallet), ecdsa.address());
    wallet.register_default_flex_signer(flex_signer);
    assert_eq!(default(&wallet), flex_address);
    wallet.register_default_signer(other_ecdsa.clone());
    assert_eq!(default(&wallet), other_ecdsa.address());

    wallet.set_default_signer(flex_address).unwrap();
    assert_eq!(default(&wallet), flex_address);
    wallet.set_default_signer(ecdsa.address()).unwrap();
    assert_eq!(default(&wallet), ecdsa.address());
    assert!(wallet
        .set_default_signer(Address::repeat_byte(0x44))
        .is_err());
    assert_eq!(default(&wallet), ecdsa.address());

    // The default signs a transaction without a sender
    wallet.set_default_signer(flex_address).unwrap();
    let signed = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, native().into())
        .await
        .unwrap();
    assert_eq!(signed.authenticate_with(&verifier), Ok(flex_address));
}

/// A FLEX_AUTH key that misbehaves in one chosen way.
struct FaultySigner {
    scheme_id: u8,
    pp: Bytes,
    auth_data_length: usize,
    address: Option<Address>,
}

#[async_trait]
impl FlexSigner for FaultySigner {
    fn scheme_id(&self) -> u8 {
        self.scheme_id
    }

    fn public_key(&self) -> &[u8] {
        &self.pp
    }

    fn address(&self) -> Address {
        self.address
            .unwrap_or_else(|| flex::address(self.scheme_id, &self.pp))
    }

    async fn sign_digest(&self, digest: &B256) -> alloy_signer::Result<Bytes> {
        Ok(digest
            .iter()
            .copied()
            .cycle()
            .take(self.auth_data_length)
            .collect())
    }
}

#[tokio::test]
async fn faulty_flex_keys_fail_closed() {
    let (pp_length, auth_data_length) = flex::scheme_lengths(flex::ML_DSA_65).unwrap();
    let faults = [
        // A signature one byte short
        FaultySigner {
            scheme_id: flex::ML_DSA_65,
            pp: vec![1; pp_length].into(),
            auth_data_length: auth_data_length - 1,
            address: None,
        },
        // A key of the other scheme's length
        FaultySigner {
            scheme_id: flex::ML_DSA_65,
            pp: vec![1; 32].into(),
            auth_data_length,
            address: None,
        },
        // An address that is not the key's
        FaultySigner {
            scheme_id: flex::ML_DSA_65,
            pp: vec![1; pp_length].into(),
            auth_data_length,
            address: Some(Address::repeat_byte(0x55)),
        },
        // A scheme Level 1 does not define
        FaultySigner {
            scheme_id: 0x03,
            pp: vec![1; pp_length].into(),
            auth_data_length,
            address: None,
        },
    ];
    for fault in faults {
        let wallet = MonadWallet::from_flex_signer(fault);
        let error = NetworkWallet::<MonadNetwork>::sign_transaction(&wallet, native().into())
            .await
            .unwrap_err();
        assert!(!error.to_string().is_empty());
    }
}
