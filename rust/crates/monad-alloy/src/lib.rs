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

#![doc = include_str!("../README.md")]

mod fillers;
mod network;
#[cfg(feature = "post-quantum")]
mod post_quantum;
mod provider;
mod request;
mod wallet;

pub use fillers::{MonadFillers, MonadGasFiller};
pub use monad_transaction as transaction;
pub use monad_transaction::{
    rpc, FlexAuth, MonadAuth, ReceiptEnvelope, TxEnvelope, TxMonad, TxType, TypedTransaction,
};
pub use network::MonadNetwork;
#[cfg(feature = "post-quantum")]
pub use post_quantum::{MlDsa65Signer, SlhDsaSha2128sSigner};
pub use provider::{
    provider_builder, MonadLayer, MonadProvider, MonadProviderBuilder, MonadProviderExt,
};
pub use request::MonadTransactionRequest;
pub use wallet::{FlexSigner, MonadWallet};
