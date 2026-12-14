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

//! Transactions signed by monad-alloy's FLEX_AUTH keys authenticate through the shared C++
//! verifier, on the path nodes use, so the wallet's libraries and the node's agree.

use alloy_eips::eip2930::{AccessList, AccessListItem};
use alloy_network::NetworkWallet;
use alloy_primitives::{Address, Bytes, TxKind, B256};
use monad_alloy::{
    FlexSigner, MlDsa65Signer, MonadNetwork, MonadWallet, SlhDsaSha2128sSigner, TxMonad,
};
use monad_flex_auth::Verifier;
use monad_transaction::{AuthError, TxEnvelope, MONAD_DEVNET_CHAIN_ID};

fn transfer() -> TxMonad {
    TxMonad {
        chain_id: MONAD_DEVNET_CHAIN_ID,
        nonce: 1,
        gas_limit: 21_000,
        max_fee_per_gas: 200_000_000_000,
        max_priority_fee_per_gas: 2_000_000_000,
        to: TxKind::Call(Address::repeat_byte(0x11)),
        ..Default::default()
    }
}

/// A transfer, a contract creation and a call with an access list.
fn transactions() -> [TxMonad; 3] {
    [
        transfer(),
        TxMonad {
            to: TxKind::Create,
            gas_limit: 100_000,
            input: Bytes::from_static(&[
                0x60, 0x2a, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3,
            ]),
            ..transfer()
        },
        TxMonad {
            gas_limit: 30_000,
            access_list: Some(AccessList(vec![AccessListItem {
                address: Address::repeat_byte(0x22),
                storage_keys: vec![B256::ZERO, B256::with_last_byte(1)],
            }])),
            ..transfer()
        },
    ]
}

fn sign_with(wallet: &MonadWallet, tx: TxMonad) -> TxEnvelope {
    futures::executor::block_on(NetworkWallet::<MonadNetwork>::sign_transaction(
        wallet,
        tx.into(),
    ))
    .unwrap()
}

fn sign(signer: impl FlexSigner + 'static) -> (TxEnvelope, Address) {
    let address = signer.address();
    let wallet = MonadWallet::from_flex_signer(signer);
    (sign_with(&wallet, transfer()), address)
}

#[test]
fn every_kind_of_transaction_authenticates_for_both_keys() {
    let wallets = [
        MonadWallet::from_flex_signer(MlDsa65Signer::random().unwrap()),
        MonadWallet::from_flex_signer(SlhDsaSha2128sSigner::random().unwrap()),
        MonadWallet::from_flex_signer(SlhDsaSha2128sSigner::random().unwrap().deterministic()),
    ];
    for wallet in &wallets {
        let address = NetworkWallet::<MonadNetwork>::default_signer_address(wallet);
        for tx in transactions() {
            let signed = sign_with(wallet, tx);
            assert_eq!(signed.authenticate_with(&Verifier), Ok(address));
        }
    }
}

#[test]
fn wallet_keys_authenticate_through_the_shared_verifier() {
    for (tx, address) in [
        sign(MlDsa65Signer::random().unwrap()),
        sign(SlhDsaSha2128sSigner::random().unwrap()),
    ] {
        assert_eq!(tx.authenticate_with(&Verifier), Ok(address));

        // One flipped bit of the signature fails verification
        let TxEnvelope::Monad(signed) = &tx else {
            unreachable!()
        };
        let mut flex_auth = signed.signature().as_flex().unwrap().clone();
        let mut auth_data = flex_auth.auth_data.to_vec();
        auth_data[0] ^= 1;
        flex_auth.auth_data = auth_data.into();
        let forged = TxEnvelope::from(signed.tx().clone().into_flex_signed(flex_auth));
        assert_eq!(
            forged.authenticate_with(&Verifier),
            Err(AuthError::InvalidSignature)
        );
    }
}
