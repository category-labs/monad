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

use std::borrow::Cow;

use alloy_consensus::{crypto::secp256k1, transaction::TxHashable, SignableTransaction, Signed};
use alloy_eips::{eip7928::BlockAccessList, BlockId, BlockNumberOrTag};
use alloy_json_rpc::{RpcRecv, RpcSend};
use alloy_primitives::{
    Address, BlockHash, BlockNumber, Bytes, StorageKey, StorageValue, TxHash, B256, U128, U256, U64,
};
use alloy_provider::{
    fillers::JoinFill,
    utils::{Eip1559Estimation, Eip1559Estimator},
    EthCall, EthCallMany, EthGetBlock, FilterPollerBuilder, Identity, PendingTransaction,
    PendingTransactionBuilder, PendingTransactionConfig, PendingTransactionError, Provider,
    ProviderBuilder, ProviderCall, ProviderLayer, RootProvider, RpcWithBlock, SendableTx, Stack,
    WatchBlocks, WatchHeaders,
};
#[cfg(feature = "pubsub")]
use alloy_provider::{GetSubscription, SubFullBlocks};
use alloy_rpc_client::NoParams;
#[cfg(feature = "pubsub")]
use alloy_rpc_types_eth::pubsub::{Params, SubscriptionKind};
use alloy_rpc_types_eth::{
    erc4337::TransactionConditional,
    simulate::{SimulatePayload, SimulatedBlock},
    AccessListResult, Bundle, EIP1186AccountProofResponse, EthCallResponse, FeeHistory,
    FillTransaction, Filter, FilterChanges, Index, Log, StorageValuesRequest,
    StorageValuesResponse, SyncStatus,
};
use alloy_transport::{TransportError, TransportErrorKind, TransportResult};
use monad_transaction::{rpc, MonadAuth, TxEnvelope, TxMonad, TxType};
use serde_json::value::RawValue;

use crate::{MonadFillers, MonadNetwork, MonadTransactionRequest};

/// Install below Alloy's fillers so envelopes are signed before submission adaptation.
#[derive(Clone, Copy, Debug, Default)]
pub struct MonadLayer;

impl<P: Provider<MonadNetwork>> ProviderLayer<P, MonadNetwork> for MonadLayer {
    type Provider = MonadProvider<P>;
    fn layer(&self, inner: P) -> Self::Provider {
        MonadProvider::new(inner)
    }
}

/// An Alloy provider with native submission encoding and canonical hash checks.
#[derive(Clone, Debug)]
pub struct MonadProvider<P> {
    inner: P,
}

impl<P> MonadProvider<P> {
    /// Wrap an existing provider with native submission handling.
    pub fn new(inner: P) -> Self {
        Self { inner }
    }

    /// Access the wrapped provider.
    pub fn inner(&self) -> &P {
        &self.inner
    }

    /// Mutably access the wrapped provider.
    pub fn inner_mut(&mut self) -> &mut P {
        &mut self.inner
    }

    /// Recover the wrapped provider.
    pub fn into_inner(self) -> P {
        self.inner
    }
}

pub type MonadProviderBuilder =
    ProviderBuilder<Stack<MonadLayer, Identity>, JoinFill<Identity, MonadFillers>, MonadNetwork>;

/// Construct a provider with gas, nonce, chain ID, and native submission support.
/// Add `.wallet(EthereumWallet::from(signer))` for local signing.
pub fn provider_builder() -> MonadProviderBuilder {
    ProviderBuilder::<Identity, Identity, MonadNetwork>::default()
        .with_recommended_fillers()
        .layer(MonadLayer)
}

fn checked_native_submission(tx: &Signed<TxMonad, MonadAuth>) -> TransportResult<(Vec<u8>, B256)> {
    match tx.signature() {
        // The signature must recover with a low `s`, and a SENDER feature must name the signer.
        MonadAuth::Ecdsa(signature) => {
            let signer = secp256k1::recover_signer(signature, tx.tx().signature_hash())
                .map_err(TransportError::local_usage)?;
            tx.tx()
                .check_sender(signer)
                .map_err(TransportError::local_usage)?;
        }
        // The node verifies the signature; check everything that needs no verifier.
        MonadAuth::Flex(flex) => {
            tx.tx()
                .check_flex_sender(flex)
                .map_err(TransportError::local_usage)?;
        }
        MonadAuth::Projected => {
            return Err(TransportError::local_usage_str(
                "a projected transaction lacks its key and signature; send its raw bytes",
            ));
        }
    }
    if tx.tx().max_priority_fee_per_gas > tx.tx().max_fee_per_gas {
        return Err(TransportError::local_usage_str(
            "maxPriorityFeePerGas exceeds maxFeePerGas",
        ));
    }
    // A manually constructed Signed can carry a caller-supplied hash.
    Ok((
        tx.tx().encode_submission(tx.signature()),
        tx.tx().tx_hash(tx.signature()),
    ))
}

/// Signed-envelope synchronous submission, available on every Monad provider.
/// Raw RPC methods retain Alloy's literal-byte semantics: pass `encode_submission()`.
#[cfg_attr(target_family = "wasm", async_trait::async_trait(?Send))]
#[cfg_attr(not(target_family = "wasm"), async_trait::async_trait)]
pub trait MonadProviderExt: Provider<MonadNetwork> {
    async fn send_tx_envelope_sync(
        &self,
        tx: TxEnvelope,
    ) -> TransportResult<rpc::TransactionReceipt> {
        let TxEnvelope::Monad(native) = &tx else {
            return self
                .send_raw_transaction_sync(&tx.encode_submission())
                .await;
        };
        let (wire, expected_hash) = checked_native_submission(native)?;
        let receipt = self.send_raw_transaction_sync(&wire).await?;
        if receipt.transaction_hash != expected_hash || receipt.inner.tx_type() != TxType::Monad {
            return Err(TransportErrorKind::custom_str(&format!(
                "RPC returned an inconsistent receipt for native transaction {expected_hash}"
            )));
        }
        Ok(receipt)
    }
}
impl<P: Provider<MonadNetwork> + ?Sized> MonadProviderExt for P {}

// Alloy provider defaults call the root client. Forward queries so inner layers can
// choose the block, batch calls or serve cached responses.
macro_rules! forward_queries {
    ($(fn $name:ident $(<$lt:lifetime>)? (&self $(, $arg:ident: $ty:ty)*) -> $ret:ty;)*) => {
        $(fn $name $(<$lt>)? (&self $(, $arg: $ty)*) -> $ret {
            self.inner.$name($($arg),*)
        })*
    };
}

#[cfg_attr(target_family = "wasm", async_trait::async_trait(?Send))]
#[cfg_attr(not(target_family = "wasm"), async_trait::async_trait)]
impl<P: Provider<MonadNetwork>> Provider<MonadNetwork> for MonadProvider<P> {
    fn root(&self) -> &RootProvider<MonadNetwork> {
        self.inner.root()
    }

    forward_queries! {
        fn get_accounts(&self) -> ProviderCall<NoParams, Vec<Address>>;
        fn get_blob_base_fee(&self) -> ProviderCall<NoParams, U128, u128>;
        fn get_block_number(&self) -> ProviderCall<NoParams, U64, BlockNumber>;
        fn call(&self, tx: MonadTransactionRequest) -> EthCall<MonadNetwork, Bytes>;
        fn call_many<'req>(&self, bundles: &'req [Bundle]) -> EthCallMany<'req, MonadNetwork, Vec<Vec<EthCallResponse>>>;
        fn simulate<'req>(&self, payload: &'req SimulatePayload) -> RpcWithBlock<&'req SimulatePayload, Vec<SimulatedBlock<rpc::Block>>>;
        fn get_chain_id(&self) -> ProviderCall<NoParams, U64, u64>;
        fn create_access_list<'a>(&self, request: &'a MonadTransactionRequest) -> RpcWithBlock<&'a MonadTransactionRequest, AccessListResult>;
        fn estimate_gas(&self, tx: MonadTransactionRequest) -> EthCall<MonadNetwork, U64, u64>;
        fn get_gas_price(&self) -> ProviderCall<NoParams, U128, u128>;
        fn get_account_info(&self, address: Address) -> RpcWithBlock<Address, alloy_rpc_types_eth::AccountInfo>;
        fn get_account(&self, address: Address) -> RpcWithBlock<Address, alloy_consensus::TrieAccount>;
        fn get_balance(&self, address: Address) -> RpcWithBlock<Address, U256, U256>;
        fn get_block(&self, block: BlockId) -> EthGetBlock<rpc::Block>;
        fn get_block_by_hash(&self, hash: BlockHash) -> EthGetBlock<rpc::Block>;
        fn get_block_by_number(&self, number: BlockNumberOrTag) -> EthGetBlock<rpc::Block>;
        fn get_block_receipts(&self, block: BlockId) -> ProviderCall<(BlockId,), Option<Vec<rpc::TransactionReceipt>>>;
        fn get_code_at(&self, address: Address) -> RpcWithBlock<Address, Bytes>;
        fn get_proof(&self, address: Address, keys: Vec<StorageKey>) -> RpcWithBlock<(Address, Vec<StorageKey>), EIP1186AccountProofResponse>;
        fn get_storage_at(&self, address: Address, key: U256) -> RpcWithBlock<(Address, U256), StorageValue>;
        fn get_storage_values(&self, requests: StorageValuesRequest) -> RpcWithBlock<(StorageValuesRequest,), StorageValuesResponse>;
        fn get_transaction_by_sender_nonce(&self, sender: Address, nonce: u64) -> ProviderCall<(Address, U64), Option<rpc::Transaction>>;
        fn get_transaction_by_hash(&self, hash: TxHash) -> ProviderCall<(TxHash,), Option<rpc::Transaction>>;
        fn get_transaction_by_block_hash_and_index(&self, block_hash: B256, index: usize) -> ProviderCall<(B256, Index), Option<rpc::Transaction>>;
        fn get_raw_transaction_by_block_hash_and_index(&self, block_hash: B256, index: usize) -> ProviderCall<(B256, Index), Option<Bytes>>;
        fn get_transaction_by_block_number_and_index(&self, block_number: BlockNumberOrTag, index: usize) -> ProviderCall<(BlockNumberOrTag, Index), Option<rpc::Transaction>>;
        fn get_raw_transaction_by_block_number_and_index(&self, block_number: BlockNumberOrTag, index: usize) -> ProviderCall<(BlockNumberOrTag, Index), Option<Bytes>>;
        fn get_raw_transaction_by_hash(&self, hash: TxHash) -> ProviderCall<(TxHash,), Option<Bytes>>;
        fn get_transaction_count(&self, address: Address) -> RpcWithBlock<Address, U64, u64, fn(U64) -> u64>;
        fn get_transaction_receipt(&self, hash: TxHash) -> ProviderCall<(TxHash,), Option<rpc::TransactionReceipt>>;
        fn get_max_priority_fee_per_gas(&self) -> ProviderCall<NoParams, U128, u128>;
        fn syncing(&self) -> ProviderCall<NoParams, SyncStatus>;
        fn get_client_version(&self) -> ProviderCall<NoParams, String>;
        fn get_sha3(&self, data: &[u8]) -> ProviderCall<(String,), B256>;
        fn get_net_version(&self) -> ProviderCall<NoParams, U64, u64>;
        fn transaction_request(&self) -> MonadTransactionRequest;
    }

    #[cfg(feature = "pubsub")]
    forward_queries! {
        fn subscribe_blocks(&self) -> GetSubscription<(SubscriptionKind,), alloy_rpc_types_eth::Header>;
        fn subscribe_full_blocks(&self) -> SubFullBlocks<MonadNetwork>;
        fn subscribe_pending_transactions(&self) -> GetSubscription<(SubscriptionKind,), B256>;
        fn subscribe_full_pending_transactions(&self) -> GetSubscription<(SubscriptionKind, Params), rpc::Transaction>;
        fn subscribe_logs(&self, filter: &Filter) -> GetSubscription<(SubscriptionKind, Params), Log>;
    }

    #[cfg(feature = "pubsub")]
    fn subscribe<A: RpcSend, R: RpcRecv>(&self, params: A) -> GetSubscription<A, R> {
        self.inner.subscribe(params)
    }

    #[cfg(feature = "pubsub")]
    fn subscribe_to<R: RpcRecv>(&self, method: &'static str) -> GetSubscription<NoParams, R> {
        self.inner.subscribe_to(method)
    }

    #[cfg(feature = "pubsub")]
    async fn unsubscribe(&self, id: B256) -> TransportResult<()> {
        self.inner.unsubscribe(id).await
    }

    async fn get_block_number_by_id(
        &self,
        block_id: BlockId,
    ) -> TransportResult<Option<BlockNumber>> {
        self.inner.get_block_number_by_id(block_id).await
    }

    async fn estimate_eip1559_fees_with(
        &self,
        estimator: Eip1559Estimator,
    ) -> TransportResult<Eip1559Estimation> {
        self.inner.estimate_eip1559_fees_with(estimator).await
    }

    async fn estimate_eip1559_fees(&self) -> TransportResult<Eip1559Estimation> {
        self.inner.estimate_eip1559_fees().await
    }

    async fn get_fee_history(
        &self,
        block_count: u64,
        last_block: BlockNumberOrTag,
        reward_percentiles: &[f64],
    ) -> TransportResult<FeeHistory> {
        self.inner
            .get_fee_history(block_count, last_block, reward_percentiles)
            .await
    }

    async fn get_block_transaction_count_by_hash(
        &self,
        hash: BlockHash,
    ) -> TransportResult<Option<u64>> {
        self.inner.get_block_transaction_count_by_hash(hash).await
    }

    async fn get_block_transaction_count_by_number(
        &self,
        block_number: BlockNumberOrTag,
    ) -> TransportResult<Option<u64>> {
        self.inner
            .get_block_transaction_count_by_number(block_number)
            .await
    }

    async fn get_block_access_list(
        &self,
        block: BlockId,
    ) -> TransportResult<Option<BlockAccessList>> {
        self.inner.get_block_access_list(block).await
    }

    async fn get_block_access_list_by_hash(
        &self,
        hash: BlockHash,
    ) -> TransportResult<Option<BlockAccessList>> {
        self.inner.get_block_access_list_by_hash(hash).await
    }

    async fn get_block_access_list_by_number(
        &self,
        number: BlockNumberOrTag,
    ) -> TransportResult<Option<BlockAccessList>> {
        self.inner.get_block_access_list_by_number(number).await
    }

    async fn get_block_access_list_raw(&self, block: BlockId) -> TransportResult<Option<Bytes>> {
        self.inner.get_block_access_list_raw(block).await
    }

    async fn get_header(
        &self,
        block: BlockId,
    ) -> TransportResult<Option<alloy_rpc_types_eth::Header>> {
        self.inner.get_header(block).await
    }

    async fn get_header_by_hash(
        &self,
        hash: BlockHash,
    ) -> TransportResult<Option<alloy_rpc_types_eth::Header>> {
        self.inner.get_header_by_hash(hash).await
    }

    async fn get_header_by_number(
        &self,
        number: BlockNumberOrTag,
    ) -> TransportResult<Option<alloy_rpc_types_eth::Header>> {
        self.inner.get_header_by_number(number).await
    }

    async fn watch_blocks(&self) -> TransportResult<FilterPollerBuilder<B256>> {
        self.inner.watch_blocks().await
    }

    async fn watch_full_blocks(&self) -> TransportResult<WatchBlocks<rpc::Block>> {
        self.inner.watch_full_blocks().await
    }

    async fn watch_headers(&self) -> TransportResult<WatchHeaders<alloy_rpc_types_eth::Header>> {
        self.inner.watch_headers().await
    }

    async fn watch_pending_transactions(&self) -> TransportResult<FilterPollerBuilder<B256>> {
        self.inner.watch_pending_transactions().await
    }

    async fn watch_logs(&self, filter: &Filter) -> TransportResult<FilterPollerBuilder<Log>> {
        self.inner.watch_logs(filter).await
    }

    async fn watch_full_pending_transactions(
        &self,
    ) -> TransportResult<FilterPollerBuilder<rpc::Transaction>> {
        self.inner.watch_full_pending_transactions().await
    }

    async fn get_filter_changes_dyn(&self, id: U256) -> TransportResult<FilterChanges> {
        self.inner.get_filter_changes_dyn(id).await
    }

    async fn get_filter_logs(&self, id: U256) -> TransportResult<Vec<Log>> {
        self.inner.get_filter_logs(id).await
    }

    async fn uninstall_filter(&self, id: U256) -> TransportResult<bool> {
        self.inner.uninstall_filter(id).await
    }

    async fn watch_pending_transaction(
        &self,
        config: PendingTransactionConfig,
    ) -> Result<PendingTransaction, PendingTransactionError> {
        self.inner.watch_pending_transaction(config).await
    }

    async fn get_logs(&self, filter: &Filter) -> TransportResult<Vec<Log>> {
        self.inner.get_logs(filter).await
    }

    async fn get_uncle(&self, tag: BlockId, idx: u64) -> TransportResult<Option<rpc::Block>> {
        self.inner.get_uncle(tag, idx).await
    }

    async fn get_uncle_count(&self, tag: BlockId) -> TransportResult<u64> {
        self.inner.get_uncle_count(tag).await
    }

    async fn new_block_filter(&self) -> TransportResult<U256> {
        self.inner.new_block_filter().await
    }

    async fn new_filter(&self, filter: &Filter) -> TransportResult<U256> {
        self.inner.new_filter(filter).await
    }

    async fn new_pending_transactions_filter(&self, full: bool) -> TransportResult<U256> {
        self.inner.new_pending_transactions_filter(full).await
    }

    async fn send_raw_transaction(
        &self,
        encoded_tx: &[u8],
    ) -> TransportResult<PendingTransactionBuilder<MonadNetwork>> {
        self.inner.send_raw_transaction(encoded_tx).await
    }

    async fn send_raw_transaction_sync(
        &self,
        encoded_tx: &[u8],
    ) -> TransportResult<rpc::TransactionReceipt> {
        self.inner.send_raw_transaction_sync(encoded_tx).await
    }

    async fn send_raw_transaction_conditional(
        &self,
        encoded_tx: &[u8],
        conditional: TransactionConditional,
    ) -> TransportResult<PendingTransactionBuilder<MonadNetwork>> {
        self.inner
            .send_raw_transaction_conditional(encoded_tx, conditional)
            .await
    }

    async fn sign_transaction(&self, tx: MonadTransactionRequest) -> TransportResult<Bytes> {
        self.inner.sign_transaction(tx).await
    }

    async fn raw_request_dyn(
        &self,
        method: Cow<'static, str>,
        params: &RawValue,
    ) -> TransportResult<Box<RawValue>> {
        self.inner.raw_request_dyn(method, params).await
    }

    async fn get_filter_changes<R: RpcRecv>(&self, id: U256) -> TransportResult<Vec<R>> {
        self.inner.get_filter_changes(id).await
    }

    async fn raw_request<A: RpcSend, R: RpcRecv>(
        &self,
        method: Cow<'static, str>,
        params: A,
    ) -> TransportResult<R> {
        self.inner.raw_request(method, params).await
    }

    async fn fill_transaction(
        &self,
        tx: MonadTransactionRequest,
    ) -> TransportResult<FillTransaction<TxEnvelope>> {
        tx.validate().map_err(TransportError::local_usage_str)?;
        self.inner.fill_transaction(tx).await
    }

    async fn send_transaction_internal(
        &self,
        tx: SendableTx<MonadNetwork>,
    ) -> TransportResult<PendingTransactionBuilder<MonadNetwork>> {
        if let SendableTx::Builder(request) = &tx {
            request
                .validate()
                .map_err(TransportError::local_usage_str)?;
        }
        match tx {
            SendableTx::Envelope(TxEnvelope::Monad(tx)) => {
                let (wire, expected_hash) = checked_native_submission(&tx)?;
                let pending = self.inner.send_raw_transaction(&wire).await?;
                if *pending.tx_hash() != expected_hash {
                    return Err(TransportErrorKind::custom_str(&format!(
                        "RPC returned hash {} for native transaction {}",
                        pending.tx_hash(),
                        expected_hash
                    )));
                }
                Ok(pending)
            }
            SendableTx::Builder(ref request) if request.is_native() => {
                Err(TransportError::local_usage_str(
                    "native transactions require a local wallet; configure the wallet filler",
                ))
            }
            other => self.inner.send_transaction_internal(other).await,
        }
    }

    async fn send_transaction_sync_internal(
        &self,
        tx: SendableTx<MonadNetwork>,
    ) -> TransportResult<rpc::TransactionReceipt> {
        if let SendableTx::Builder(request) = &tx {
            request
                .validate()
                .map_err(TransportError::local_usage_str)?;
        }
        match tx {
            SendableTx::Envelope(tx) if tx.is_monad() => self.inner.send_tx_envelope_sync(tx).await,
            SendableTx::Builder(ref request) if request.is_native() => {
                Err(TransportError::local_usage_str(
                    "native transactions require a local wallet; configure the wallet filler",
                ))
            }
            other => self.inner.send_transaction_sync_internal(other).await,
        }
    }
}
