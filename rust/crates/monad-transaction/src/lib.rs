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

//! Canonical transaction identity is independent of the RPC submission wrapper.
//! Native fees use u128, outer chain IDs use u64, and values use U256.
//! Native receipts carry the four standard fields and require an EIP-658 status.

mod envelope;
pub mod flex;
mod framing;
mod native;
mod receipt;
pub mod rpc;
mod typed;
pub use envelope::{AuthError, SubmissionDecodeError, TxEnvelope, TxType};
pub use flex::{FlexAuth, FlexVerifier};
pub use native::{MonadAuth, TxMonad};
pub use receipt::{MonadReceipt, ReceiptEnvelope};
pub use typed::TypedTransaction;

/// EIP-2718 type byte for Monad universal transactions.
pub const MONAD_TX_TYPE: u8 = 0x40;
/// Chain ID used by the built-in devnet and client examples. Activation follows the execution revision.
pub const MONAD_DEVNET_CHAIN_ID: u64 = 20143;
