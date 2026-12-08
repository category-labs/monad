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

//! Ethereum JSON-RPC response types with native transaction and receipt envelopes.
use alloy_consensus::{transaction::Recovered, Transaction as ConsensusTransaction};
use alloy_eips::{eip2930::AccessList, eip7702::SignedAuthorization, Encodable2718, Typed2718};
use alloy_network_primitives::TransactionResponse;
use alloy_primitives::{Address, Bytes, TxKind, B256, U256};
pub use alloy_rpc_types::FeeHistory;
use alloy_rpc_types::{Header, Log};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{ReceiptEnvelope, TxEnvelope};

pub type TransactionReceipt<T = ReceiptEnvelope<Log>> = alloy_rpc_types::TransactionReceipt<T>;
pub type Block<T = Transaction, H = Header> = alloy_rpc_types::Block<T, H>;

/// Mined or pending transaction with the metadata returned by Ethereum RPCs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transaction<T = TxEnvelope> {
    pub inner: Recovered<T>,
    pub block_hash: Option<B256>,
    pub block_number: Option<u64>,
    pub transaction_index: Option<u64>,
    pub effective_gas_price: Option<u128>,
    pub block_timestamp: Option<u64>,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Metadata {
    block_hash: Option<B256>,
    #[serde(default, with = "alloy_serde::quantity::opt")]
    block_number: Option<u64>,
    #[serde(default, with = "alloy_serde::quantity::opt")]
    transaction_index: Option<u64>,
    from: Address,
    #[serde(skip_serializing_if = "Option::is_none")]
    gas_price: Option<U256>,
    #[serde(
        default,
        with = "alloy_serde::quantity::opt",
        skip_serializing_if = "Option::is_none"
    )]
    block_timestamp: Option<u64>,
}

#[derive(Serialize, Deserialize)]
struct Wire<T> {
    #[serde(flatten)]
    envelope: T,
    #[serde(flatten)]
    metadata: Metadata,
}

impl<T: ConsensusTransaction + Serialize> Serialize for Transaction<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let tx = self.inner.inner();
        let gas_price = if tx.gas_price().is_none() {
            self.effective_gas_price.map(U256::from)
        } else {
            None
        };
        Wire {
            envelope: tx,
            metadata: Metadata {
                block_hash: self.block_hash,
                block_number: self.block_number,
                transaction_index: self.transaction_index,
                from: self.inner.signer(),
                gas_price,
                block_timestamp: self.block_timestamp,
            },
        }
        .serialize(serializer)
    }
}

impl<'de, T: ConsensusTransaction + Deserialize<'de>> Deserialize<'de> for Transaction<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let Wire {
            envelope: mut fields,
            metadata,
        } = Wire::<serde_json::Map<String, serde_json::Value>>::deserialize(deserializer)?;
        let projected = fields.get("type").and_then(|v| v.as_str()) == Some("0x40")
            && fields
                .get("accessList")
                .and_then(|v| v.as_array())
                .is_some_and(Vec::is_empty);
        // Both signed forms project to []. The strict envelope decoder checks the claimed
        // hash on each interpretation, preferring the explicitly signed list.
        let envelope = if projected {
            T::deserialize(serde_json::Value::Object(fields.clone())).or_else(|original| {
                fields.remove("accessList");
                T::deserialize(serde_json::Value::Object(fields)).map_err(|_| original)
            })
        } else {
            T::deserialize(serde_json::Value::Object(fields))
        }
        .map_err(serde::de::Error::custom)?;
        let effective_gas_price = match (envelope.gas_price(), metadata.gas_price) {
            (Some(price), _) => Some(price),
            (None, Some(price)) if envelope.ty() == crate::MONAD_TX_TYPE => {
                Some(u128::try_from(price).map_err(serde::de::Error::custom)?)
            }
            (None, price) => price.map(|p| p.saturating_to()),
        };
        Ok(Self {
            inner: Recovered::new_unchecked(envelope, metadata.from),
            block_hash: metadata.block_hash,
            block_number: metadata.block_number,
            transaction_index: metadata.transaction_index,
            block_timestamp: metadata.block_timestamp,
            effective_gas_price,
        })
    }
}

impl<T: Default> Default for Transaction<T> {
    fn default() -> Self {
        Self {
            inner: Recovered::new_unchecked(T::default(), Address::ZERO),
            block_hash: None,
            block_number: None,
            transaction_index: None,
            effective_gas_price: None,
            block_timestamp: None,
        }
    }
}

impl<T: ConsensusTransaction> Transaction<T> {
    /// Construct a mined response using Alloy's block and fee metadata.
    pub fn from_transaction(
        tx: Recovered<T>,
        info: alloy_consensus::transaction::TransactionInfo,
    ) -> Self {
        let tx = alloy_rpc_types::Transaction::from_transaction(tx, info);
        Self {
            inner: tx.inner,
            block_hash: tx.block_hash,
            block_number: tx.block_number,
            transaction_index: tx.transaction_index,
            block_timestamp: tx.block_timestamp,
            effective_gas_price: tx.effective_gas_price,
        }
    }
}

impl<T> Transaction<T> {
    pub fn into_inner(self) -> T {
        self.inner.into_inner()
    }
}

impl<T> AsRef<T> for Transaction<T> {
    fn as_ref(&self) -> &T {
        self.inner.inner()
    }
}

impl<T: Typed2718> Typed2718 for Transaction<T> {
    fn ty(&self) -> u8 {
        self.inner.ty()
    }
}

impl<T: ConsensusTransaction> ConsensusTransaction for Transaction<T> {
    fn chain_id(&self) -> Option<u64> {
        self.inner.chain_id()
    }
    fn nonce(&self) -> u64 {
        self.inner.nonce()
    }
    fn gas_limit(&self) -> u64 {
        self.inner.gas_limit()
    }
    fn gas_price(&self) -> Option<u128> {
        self.inner.gas_price()
    }
    fn max_fee_per_gas(&self) -> u128 {
        self.inner.max_fee_per_gas()
    }
    fn max_priority_fee_per_gas(&self) -> Option<u128> {
        self.inner.max_priority_fee_per_gas()
    }
    fn max_fee_per_blob_gas(&self) -> Option<u128> {
        self.inner.max_fee_per_blob_gas()
    }
    fn priority_fee_or_price(&self) -> u128 {
        self.inner.priority_fee_or_price()
    }
    fn is_dynamic_fee(&self) -> bool {
        self.inner.is_dynamic_fee()
    }
    fn kind(&self) -> TxKind {
        self.inner.kind()
    }
    fn is_create(&self) -> bool {
        self.inner.is_create()
    }
    fn value(&self) -> U256 {
        self.inner.value()
    }
    fn input(&self) -> &Bytes {
        self.inner.input()
    }
    fn access_list(&self) -> Option<&AccessList> {
        self.inner.access_list()
    }
    fn blob_versioned_hashes(&self) -> Option<&[B256]> {
        self.inner.blob_versioned_hashes()
    }
    fn authorization_list(&self) -> Option<&[SignedAuthorization]> {
        self.inner.authorization_list()
    }
    fn effective_gas_price(&self, base_fee: Option<u64>) -> u128 {
        self.inner.effective_gas_price(base_fee)
    }
}

impl<T: ConsensusTransaction + Encodable2718> TransactionResponse for Transaction<T> {
    fn tx_hash(&self) -> B256 {
        self.inner.trie_hash()
    }
    fn block_hash(&self) -> Option<B256> {
        self.block_hash
    }
    fn block_number(&self) -> Option<u64> {
        self.block_number
    }
    fn transaction_index(&self) -> Option<u64> {
        self.transaction_index
    }
    fn from(&self) -> Address {
        self.inner.signer()
    }
}
