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

use alloy_network::{
    BuildResult, Ethereum, NetworkTransactionBuilder, NetworkWallet, TransactionBuilder,
    TransactionBuilderError,
};
use alloy_primitives::{Address, Bytes, TxKind, U256};
use alloy_rpc_types_eth::{AccessList, TransactionInput, TransactionInputKind, TransactionRequest};
use monad_transaction::{rpc, TxEnvelope, TxMonad, TxType, TypedTransaction, MONAD_TX_TYPE};
use serde::{Deserialize, Deserializer, Serialize};

use crate::MonadNetwork;

/// Ethereum request fields with explicit `0x40` selection and native validation.
/// `Default` retains Ethereum inference; [`Self::native`] opts into Monad encoding.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct MonadTransactionRequest {
    pub inner: TransactionRequest,
}

impl MonadTransactionRequest {
    pub fn native() -> Self {
        Self {
            inner: TransactionRequest {
                transaction_type: Some(MONAD_TX_TYPE),
                ..Default::default()
            },
        }
    }

    pub fn is_native(&self) -> bool {
        self.inner.transaction_type == Some(MONAD_TX_TYPE)
    }

    pub fn with_type(mut self, ty: TxType) -> Self {
        self.inner.transaction_type = Some(ty.into());
        self
    }

    /// Validate supplied fields without requiring the fields supplied by fillers.
    pub fn validate(&self) -> Result<(), &'static str> {
        let ty = self
            .inner
            .transaction_type
            .map(TxType::try_from)
            .transpose()
            .map_err(|_| "unsupported transaction type")?;
        self.validate_fields(ty)
    }

    fn validate_fields(&self, ty: Option<TxType>) -> Result<(), &'static str> {
        let tx = &self.inner;
        tx.input
            .unique_input()
            .map_err(|_| "input and data disagree")?;
        let Some(ty) = ty else { return Ok(()) };
        if ty == TxType::Monad {
            return self.validate_native();
        }
        let legacy_fees = matches!(ty, TxType::Legacy | TxType::Eip2930);
        if legacy_fees && (tx.max_fee_per_gas.is_some() || tx.max_priority_fee_per_gas.is_some())
            || !legacy_fees && tx.gas_price.is_some()
        {
            return Err("fee fields conflict with the selected transaction type");
        }
        if ty == TxType::Legacy && tx.access_list.is_some() {
            return Err("legacy transactions cannot include an access list");
        }
        if ty != TxType::Eip7702 && tx.authorization_list.is_some() {
            return Err("authorizationList requires type 0x04");
        }
        if ty != TxType::Eip4844
            && (tx.max_fee_per_blob_gas.is_some()
                || tx.blob_versioned_hashes.is_some()
                || tx.sidecar.is_some())
        {
            return Err("blob fields require type 0x03");
        }
        if matches!(ty, TxType::Eip4844 | TxType::Eip7702) && tx.to == Some(TxKind::Create) {
            return Err("selected transaction type requires a recipient");
        }
        Ok(())
    }

    fn validate_native(&self) -> Result<(), &'static str> {
        let tx = &self.inner;
        if tx.gas_price.is_some() {
            return Err("native transactions require fee caps, not gasPrice");
        }
        if tx.authorization_list.is_some() {
            return Err("native authorization lists are not supported");
        }
        if tx.max_fee_per_blob_gas.is_some()
            || tx.blob_versioned_hashes.is_some()
            || tx.sidecar.is_some()
        {
            return Err("native blob transactions are not supported");
        }
        if let (Some(max), Some(priority)) = (tx.max_fee_per_gas, tx.max_priority_fee_per_gas) {
            if priority > max {
                return Err("maxPriorityFeePerGas exceeds maxFeePerGas");
            }
        }
        Ok(())
    }

    fn missing_native(&self) -> Vec<&'static str> {
        let tx = &self.inner;
        let mut missing = Vec::new();
        if tx.to.is_none() {
            missing.push("to");
        }
        if tx.chain_id.is_none() {
            missing.push("chainId");
        }
        if tx.nonce.is_none() {
            missing.push("nonce");
        }
        if tx.gas.is_none() {
            missing.push("gas");
        }
        if tx.max_fee_per_gas.is_none() {
            missing.push("maxFeePerGas");
        }
        if tx.max_priority_fee_per_gas.is_none() {
            missing.push("maxPriorityFeePerGas");
        }
        missing
    }
}

impl<'de> Deserialize<'de> for MonadTransactionRequest {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct RequestVisitor;
        impl<'de> serde::de::Visitor<'de> for RequestVisitor {
            type Value = serde_json::Value;

            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("a transaction object with unique fields")
            }

            fn visit_map<M: serde::de::MapAccess<'de>>(
                self,
                mut map: M,
            ) -> Result<Self::Value, M::Error> {
                let mut object = serde_json::Map::new();
                while let Some((key, value)) = map.next_entry::<String, serde_json::Value>()? {
                    if object.insert(key.clone(), value).is_some() {
                        return Err(serde::de::Error::custom(format!("duplicate field: {key}")));
                    }
                }
                Ok(serde_json::Value::Object(object))
            }
        }
        let value = deserializer.deserialize_map(RequestVisitor)?;
        let inner = TransactionRequest::deserialize(&value).map_err(serde::de::Error::custom)?;
        let mut request = Self { inner };
        if request.is_native() {
            if value.get("to").is_some_and(serde_json::Value::is_null) {
                request.inner.to = Some(TxKind::Create);
            }
            // Reject future feature requests instead of silently signing a different transaction.
            for key in value
                .as_object()
                .ok_or_else(|| serde::de::Error::custom("expected transaction object"))?
                .keys()
            {
                if !matches!(
                    key.as_str(),
                    "type"
                        | "chainId"
                        | "from"
                        | "to"
                        | "nonce"
                        | "gas"
                        | "value"
                        | "input"
                        | "data"
                        | "maxFeePerGas"
                        | "maxPriorityFeePerGas"
                        | "accessList"
                ) {
                    return Err(serde::de::Error::custom(format!(
                        "unsupported native field: {key}"
                    )));
                }
            }
        }
        request.validate().map_err(serde::de::Error::custom)?;
        Ok(request)
    }
}

impl AsRef<TransactionRequest> for MonadTransactionRequest {
    fn as_ref(&self) -> &TransactionRequest {
        &self.inner
    }
}

impl AsMut<TransactionRequest> for MonadTransactionRequest {
    fn as_mut(&mut self) -> &mut TransactionRequest {
        &mut self.inner
    }
}

impl From<MonadTransactionRequest> for TransactionRequest {
    fn from(request: MonadTransactionRequest) -> Self {
        request.inner
    }
}

impl From<TransactionRequest> for MonadTransactionRequest {
    fn from(inner: TransactionRequest) -> Self {
        Self { inner }
    }
}
/// Requests do not carry SENDER: `from` keeps the declared sender, and a
/// [`MonadWallet`](crate::MonadWallet) sets SENDER again when a FLEX_AUTH key signs. An ECDSA
/// transaction with SENDER converts to a request that builds without it, changing its signing
/// digest and hash.
impl From<TxMonad> for MonadTransactionRequest {
    fn from(tx: TxMonad) -> Self {
        Self {
            inner: TransactionRequest {
                from: tx.sender,
                transaction_type: Some(MONAD_TX_TYPE),
                chain_id: Some(tx.chain_id),
                nonce: Some(tx.nonce),
                gas: Some(tx.gas_limit),
                max_fee_per_gas: Some(tx.max_fee_per_gas),
                max_priority_fee_per_gas: Some(tx.max_priority_fee_per_gas),
                to: Some(tx.to),
                value: Some(tx.value),
                input: TransactionInput::new(tx.input),
                access_list: tx.access_list,
                ..Default::default()
            },
        }
    }
}
impl From<TypedTransaction> for MonadTransactionRequest {
    fn from(tx: TypedTransaction) -> Self {
        match tx {
            TypedTransaction::Ethereum(tx) => Self { inner: tx.into() },
            TypedTransaction::Monad(tx) => tx.into(),
        }
    }
}
impl From<TxEnvelope> for MonadTransactionRequest {
    fn from(tx: TxEnvelope) -> Self {
        TypedTransaction::from(tx).into()
    }
}
impl From<rpc::Transaction> for MonadTransactionRequest {
    fn from(tx: rpc::Transaction) -> Self {
        let from = tx.inner.signer();
        let mut request: Self = tx.into_inner().into();
        request.inner.from = Some(from);
        request
    }
}

impl TransactionBuilder for MonadTransactionRequest {
    fn chain_id(&self) -> Option<u64> {
        self.inner.chain_id
    }
    fn set_chain_id(&mut self, id: u64) {
        self.inner.chain_id = Some(id);
    }
    fn nonce(&self) -> Option<u64> {
        self.inner.nonce
    }
    fn set_nonce(&mut self, nonce: u64) {
        self.inner.nonce = Some(nonce);
    }
    fn take_nonce(&mut self) -> Option<u64> {
        self.inner.nonce.take()
    }
    fn input(&self) -> Option<&Bytes> {
        self.inner.input.input()
    }
    fn set_input<T: Into<Bytes>>(&mut self, input: T) {
        self.inner.input = TransactionInput::new(input.into());
    }
    fn set_input_kind<T: Into<Bytes>>(&mut self, input: T, kind: TransactionInputKind) {
        self.inner.input = match kind {
            TransactionInputKind::Input => TransactionInput::new(input.into()),
            TransactionInputKind::Data => TransactionInput {
                input: None,
                data: Some(input.into()),
            },
            TransactionInputKind::Both => TransactionInput::both(input.into()),
        };
    }
    fn from(&self) -> Option<Address> {
        self.inner.from
    }
    fn set_from(&mut self, from: Address) {
        self.inner.from = Some(from);
    }
    fn kind(&self) -> Option<TxKind> {
        self.inner.to
    }
    fn clear_kind(&mut self) {
        self.inner.to = None;
    }
    fn set_kind(&mut self, kind: TxKind) {
        self.inner.to = Some(kind);
    }
    fn value(&self) -> Option<U256> {
        self.inner.value
    }
    fn set_value(&mut self, value: U256) {
        self.inner.value = Some(value);
    }
    fn gas_price(&self) -> Option<u128> {
        self.inner.gas_price
    }
    fn set_gas_price(&mut self, price: u128) {
        self.inner.gas_price = Some(price);
    }
    fn max_fee_per_gas(&self) -> Option<u128> {
        self.inner.max_fee_per_gas
    }
    fn set_max_fee_per_gas(&mut self, fee: u128) {
        self.inner.max_fee_per_gas = Some(fee);
    }
    fn max_priority_fee_per_gas(&self) -> Option<u128> {
        self.inner.max_priority_fee_per_gas
    }
    fn set_max_priority_fee_per_gas(&mut self, fee: u128) {
        self.inner.max_priority_fee_per_gas = Some(fee);
    }
    fn gas_limit(&self) -> Option<u64> {
        self.inner.gas
    }
    fn set_gas_limit(&mut self, gas: u64) {
        self.inner.gas = Some(gas);
    }
    fn access_list(&self) -> Option<&AccessList> {
        self.inner.access_list.as_ref()
    }
    fn set_access_list(&mut self, list: AccessList) {
        self.inner.access_list = Some(list);
    }
}

impl alloy_network::TransactionBuilder7702 for MonadTransactionRequest {
    fn authorization_list(&self) -> Option<&Vec<alloy_eips::eip7702::SignedAuthorization>> {
        self.inner.authorization_list.as_ref()
    }

    fn set_authorization_list(&mut self, list: Vec<alloy_eips::eip7702::SignedAuthorization>) {
        self.inner.authorization_list = Some(list);
    }
}

impl NetworkTransactionBuilder<MonadNetwork> for MonadTransactionRequest {
    fn can_submit(&self) -> bool {
        !self.is_native()
            && self.validate().is_ok()
            && NetworkTransactionBuilder::<Ethereum>::can_submit(&self.inner)
    }
    fn can_build(&self) -> bool {
        self.output_tx_type_checked().is_some()
    }
    fn complete_type(&self, ty: TxType) -> Result<(), Vec<&'static str>> {
        self.validate_fields(Some(ty))
            .map_err(|error| vec![error])?;
        match ty {
            TxType::Legacy => self.inner.complete_legacy(),
            TxType::Eip2930 => self.inner.complete_2930(),
            TxType::Eip1559 => self.inner.complete_1559(),
            TxType::Eip4844 => self.inner.complete_4844(),
            TxType::Eip7702 => self.inner.complete_7702(),
            TxType::Monad => {
                let missing = self.missing_native();
                if missing.is_empty() {
                    Ok(())
                } else {
                    Err(missing)
                }
            }
        }
    }

    fn output_tx_type(&self) -> TxType {
        self.inner
            .transaction_type
            .and_then(|ty| TxType::try_from(ty).ok())
            .unwrap_or_else(|| self.inner.preferred_type().into())
    }

    fn output_tx_type_checked(&self) -> Option<TxType> {
        self.validate().ok()?;
        if self.inner.transaction_type.is_none() {
            return self.inner.buildable_type().map(Into::into);
        }
        let ty = self.output_tx_type();
        self.complete_type(ty).ok().map(|()| ty)
    }

    fn prep_for_submission(&mut self) {
        if self.inner.transaction_type.is_none() {
            NetworkTransactionBuilder::<Ethereum>::prep_for_submission(&mut self.inner);
        } else if self.inner.transaction_type == Some(TxType::Eip4844.into()) {
            self.inner.populate_blob_hashes();
        }
    }

    fn build_unsigned(self) -> BuildResult<TypedTransaction, MonadNetwork> {
        if let Err(error) = self.validate() {
            return Err(TransactionBuilderError::Custom(error.into()).into_unbuilt(self));
        }
        if self.inner.transaction_type.is_some() {
            let ty = self.output_tx_type();
            if let Err(missing) = self.complete_type(ty) {
                return Err(
                    TransactionBuilderError::InvalidTransactionRequest(ty, missing)
                        .into_unbuilt(self),
                );
            }
        }
        if self.is_native() {
            let tx = self.inner;
            Ok(TxMonad {
                chain_id: tx.chain_id.expect("checked"),
                nonce: tx.nonce.expect("checked"),
                gas_limit: tx.gas.expect("checked"),
                max_fee_per_gas: tx.max_fee_per_gas.expect("checked"),
                max_priority_fee_per_gas: tx.max_priority_fee_per_gas.expect("checked"),
                to: tx.to.expect("required native destination"),
                value: tx.value.unwrap_or_default(),
                input: tx.input.into_input().unwrap_or_default(),
                access_list: tx.access_list,
                // A MonadWallet sets SENDER when a FLEX_AUTH key signs
                sender: None,
            }
            .into())
        } else {
            NetworkTransactionBuilder::<Ethereum>::build_unsigned(self.inner)
                .map(Into::into)
                .map_err(|error| {
                    let reason = match error.error {
                        TransactionBuilderError::InvalidTransactionRequest(ty, keys) => {
                            TransactionBuilderError::InvalidTransactionRequest(ty.into(), keys)
                        }
                        other => TransactionBuilderError::Custom(other.into()),
                    };
                    reason.into_unbuilt(error.request.into())
                })
        }
    }
    async fn build<W: NetworkWallet<MonadNetwork>>(
        self,
        wallet: &W,
    ) -> Result<TxEnvelope, TransactionBuilderError<MonadNetwork>> {
        Ok(wallet.sign_request(self).await?)
    }
}
