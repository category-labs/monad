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

use std::sync::{Arc, Mutex};

use alloy_consensus::{Receipt, SignableTransaction, Transaction};
use alloy_eips::{Decodable2718, Encodable2718, Typed2718};
use alloy_json_rpc::RequestPacket;
use alloy_network::{EthereumWallet, NetworkTransactionBuilder, TransactionBuilder};
use alloy_primitives::{keccak256, Address, Bytes, B256};
use alloy_provider::Provider;
use alloy_rpc_client::RpcClient;
use alloy_signer::SignerSync;
use alloy_signer_local::PrivateKeySigner;
use futures::FutureExt;
use monad_alloy::{
    provider_builder, rpc, FlexSigner, MonadProviderExt, MonadTransactionRequest, MonadWallet,
    ReceiptEnvelope, TxEnvelope,
};
use monad_transaction::{flex, MonadAuth};
use serde_json::{json, Value};
use tower::service_fn;

fn signer() -> PrivateKeySigner {
    PrivateKeySigner::from_bytes(&B256::with_last_byte(1)).unwrap()
}
fn complete() -> MonadTransactionRequest {
    MonadTransactionRequest::native()
        .with_chain_id(20143)
        .with_nonce(0)
        .with_gas_limit(21_000)
        .with_max_fee_per_gas(50_000_000_000)
        .with_max_priority_fee_per_gas(2_000_000_000)
        .with_to(Address::with_last_byte(2))
}
fn signed() -> TxEnvelope {
    let tx = complete().build_unsigned().unwrap();
    let sig = signer().sign_hash_sync(&tx.signature_hash()).unwrap();
    tx.into_signed(sig).into()
}
fn submitted(request: &Value) -> TxEnvelope {
    let bytes: Bytes = serde_json::from_value(request["params"][0].clone()).unwrap();
    TxEnvelope::decode_submission(&bytes).unwrap()
}
fn receipt(tx: &TxEnvelope) -> Value {
    let inner: ReceiptEnvelope<alloy_rpc_types_eth::Log> =
        ReceiptEnvelope::Monad(Receipt::default().with_bloom().try_into().unwrap());
    let mut result = serde_json::to_value(inner).unwrap();
    let object = result.as_object_mut().unwrap();
    object.extend(json!({
        "status":"0x1", "transactionHash":tx.hash(), "transactionIndex":"0x0",
        "blockHash":B256::with_last_byte(1), "blockNumber":"0x1", "gasUsed":"0x5208",
        "effectiveGasPrice":"0x77359400", "from":signer().address(), "to":Address::with_last_byte(2),
        "contractAddress":null
    }).as_object().unwrap().clone());
    result
}
fn transaction(tx: &TxEnvelope) -> Value {
    let mut value = serde_json::to_value(rpc::Transaction {
        inner: tx.clone().try_into_recovered().unwrap(),
        block_hash: Some(B256::with_last_byte(1)),
        block_number: Some(1),
        transaction_index: Some(0),
        effective_gas_price: Some(2_000_000_000),
        block_timestamp: None,
    })
    .unwrap();
    if tx.as_monad().unwrap().tx().access_list.is_none() {
        value["accessList"] = json!([]);
    }
    value["authorizationList"] = json!([]);
    value
}

fn default_response(request: &Value) -> Result<Value, Value> {
    Ok(match request["method"].as_str().unwrap() {
        "eth_chainId" => json!("0x4eaf"),
        "eth_blockNumber" => json!("0x1"),
        "eth_getTransactionCount" => json!("0x7"),
        "eth_estimateGas" => json!("0x5208"),
        "eth_feeHistory" => {
            json!({"oldestBlock":"0x1","baseFeePerGas":["0x3b9aca00","0x3b9aca00"],"gasUsedRatio":[0.5],"reward":[["0x77359400"]]})
        }
        "eth_sendRawTransaction" => json!(submitted(request).hash()),
        "eth_sendRawTransactionSync" => receipt(&submitted(request)),
        method => {
            return Err(json!({"code":-32601,"message":format!("unexpected method {method}")}))
        }
    })
}

struct Server {
    client: RpcClient,
    requests: Arc<Mutex<Vec<Value>>>,
}

impl Server {
    fn new(respond: impl Fn(&Value) -> Result<Value, Value> + Send + Sync + 'static) -> Self {
        let requests = Arc::new(Mutex::new(Vec::new()));
        let captured = requests.clone();
        let respond = Arc::new(respond);
        let service = service_fn(move |packet: RequestPacket| {
            let request = serde_json::to_value(packet).unwrap();
            let reply = |request: &Value| {
                captured.lock().unwrap().push(request.clone());
                match respond(request) {
                    Ok(result) => json!({"jsonrpc":"2.0","id":request["id"],"result":result}),
                    Err(error) => json!({"jsonrpc":"2.0","id":request["id"],"error":error}),
                }
            };
            let response = match &request {
                Value::Array(requests) => Value::Array(requests.iter().map(reply).collect()),
                single => reply(single),
            };
            std::future::ready(Ok(serde_json::from_value(response).unwrap())).boxed()
        });
        Self {
            client: RpcClient::new(service, true),
            requests,
        }
    }

    fn calls(&self, method: &str) -> Vec<Value> {
        self.requests
            .lock()
            .unwrap()
            .iter()
            .filter(|r| r["method"] == method)
            .cloned()
            .collect()
    }
}

#[tokio::test]
async fn local_wallet_submits_three_fields_and_returns_canonical_hash() {
    let server = Server::new(default_response);
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    let pending = provider.send_transaction(complete()).await.unwrap();
    assert_eq!(pending.tx_hash(), signed().hash());
    let calls = server.calls("eth_sendRawTransaction");
    assert_eq!(calls.len(), 1);
    let wire: Bytes = serde_json::from_value(calls[0]["params"][0].clone()).unwrap();
    assert!(TxEnvelope::decode_2718_exact(&wire).is_err());
    assert_eq!(submitted(&calls[0]).encoded_2718(), signed().encoded_2718());
    assert_ne!(keccak256(&wire), *pending.tx_hash());
    assert!(server.calls("eth_sendTransaction").is_empty());
}

/// A FLEX_AUTH key whose signature is its digest repeated to the SLH-DSA-SHA2-128s length.
struct PlaceholderFlexSigner(Bytes);

#[async_trait::async_trait]
impl FlexSigner for PlaceholderFlexSigner {
    fn scheme_id(&self) -> u8 {
        flex::SLH_DSA_SHA2_128S
    }

    fn public_key(&self) -> &[u8] {
        &self.0
    }

    async fn sign_digest(&self, digest: &B256) -> alloy_signer::Result<Bytes> {
        Ok(digest.iter().copied().cycle().take(7856).collect())
    }
}

#[tokio::test]
async fn flex_wallet_fills_from_its_address_and_submits_flex_auth() {
    let server = Server::new(default_response);
    let signer = PlaceholderFlexSigner(Bytes::from(vec![5; 32]));
    let address = signer.address();
    let provider = provider_builder()
        .wallet(MonadWallet::from_flex_signer(signer))
        .connect_client(server.client.clone());
    let pending = provider
        .send_transaction(MonadTransactionRequest::native().with_to(Address::with_last_byte(2)))
        .await
        .unwrap();

    // The fillers ask about the key's address, and the estimate is an ordinary 0x40 call
    let counts = server.calls("eth_getTransactionCount");
    assert_eq!(counts[0]["params"][0], json!(address));
    let estimates = server.calls("eth_estimateGas");
    assert_eq!(estimates[0]["params"][0]["from"], json!(address));
    assert_eq!(estimates[0]["params"][0]["type"], "0x40");

    let calls = server.calls("eth_sendRawTransaction");
    assert_eq!(calls.len(), 1);
    let sent = submitted(&calls[0]);
    assert_eq!(sent.hash(), pending.tx_hash());
    let native = sent.as_monad().unwrap();
    assert_eq!(native.tx().sender, Some(address));
    assert_eq!(native.tx().nonce, 7);
    let MonadAuth::Flex(flex_auth) = native.signature() else {
        panic!("expected FLEX_AUTH");
    };
    assert_eq!(flex_auth.pp, vec![5; 32]);
    assert_eq!(
        flex_auth.auth_data.len(),
        flex::scheme_lengths(flex::SLH_DSA_SHA2_128S).unwrap().1
    );
}

#[tokio::test]
async fn flex_wallet_refuses_requests_that_are_not_native() {
    let server = Server::new(default_response);
    let provider = provider_builder()
        .wallet(MonadWallet::from_flex_signer(PlaceholderFlexSigner(
            Bytes::from(vec![5; 32]),
        )))
        .connect_client(server.client.clone());
    let error = provider
        .send_transaction(MonadTransactionRequest::default().with_to(Address::with_last_byte(2)))
        .await
        .unwrap_err();
    assert!(
        error.to_string().contains("universal transactions"),
        "{error}"
    );
    assert!(server.calls("eth_sendRawTransaction").is_empty());
}

#[tokio::test]
async fn native_type_survives_chain_nonce_gas_and_fee_filling() {
    let server = Server::new(default_response);
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    let _ = provider
        .send_transaction(MonadTransactionRequest::native().with_to(Address::with_last_byte(2)))
        .await
        .unwrap();
    let estimates = server.calls("eth_estimateGas");
    assert_eq!(estimates.len(), 1);
    assert_eq!(estimates[0]["params"][0]["type"], "0x40");
    let tx = submitted(&server.calls("eth_sendRawTransaction")[0]);
    assert_eq!(tx.ty(), 0x40);
    assert_eq!(tx.chain_id(), Some(20143));
    assert_eq!(tx.nonce(), 7);
    assert_eq!(tx.gas_limit(), 21_000);
    assert_eq!(tx.max_priority_fee_per_gas(), Some(2_000_000_000));
    assert_eq!(
        server.calls("eth_getTransactionCount")[0]["params"][1],
        "pending"
    );
}

#[tokio::test]
async fn native_fee_filling_preserves_either_explicit_cap() {
    let gwei = 1_000_000_000;
    for (cap, tip, expected_cap, expected_tip) in [
        (Some(50 * gwei), None, 50 * gwei, 2 * gwei),
        (Some(1_500_000_000), None, 1_500_000_000, 1_500_000_000),
        (None, Some(123), 4 * gwei, 123),
        (None, Some(10 * gwei), 12 * gwei, 10 * gwei),
        (None, Some(u128::MAX), u128::MAX, u128::MAX),
    ] {
        let server = Server::new(default_response);
        let provider = provider_builder()
            .wallet(EthereumWallet::from(signer()))
            .connect_client(server.client.clone());
        let mut request = complete();
        request.inner.max_fee_per_gas = cap;
        request.inner.max_priority_fee_per_gas = tip;
        let _ = provider.send_transaction(request).await.unwrap();
        let tx = submitted(&server.calls("eth_sendRawTransaction")[0]);
        assert_eq!(tx.max_fee_per_gas(), expected_cap);
        assert_eq!(tx.max_priority_fee_per_gas(), Some(expected_tip));
    }
}

#[tokio::test]
async fn native_fee_estimation_never_falls_back_to_legacy() {
    let server = Server::new(|request| {
        if request["method"] == "eth_feeHistory" {
            return Ok(
                json!({"oldestBlock":"0x1","baseFeePerGas":[],"gasUsedRatio":[],"reward":[]}),
            );
        }
        if request["method"] == "eth_getBlockByNumber" {
            let mut block = serde_json::to_value(<rpc::Block>::default()).unwrap();
            block.as_object_mut().unwrap().remove("baseFeePerGas");
            return Ok(block);
        }
        default_response(request)
    });
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    let mut request = complete();
    request.inner.max_fee_per_gas = None;
    assert!(provider.send_transaction(request).await.is_err());
    assert!(server.calls("eth_gasPrice").is_empty());
    assert!(server.calls("eth_sendRawTransaction").is_empty());
}

#[tokio::test]
async fn raw_native_submission_bytes_pass_through_for_both_send_methods() {
    let server = Server::new(default_response);
    let provider = provider_builder().connect_client(server.client.clone());
    let envelope = signed();
    let raw = envelope.encode_submission();
    assert_eq!(
        provider.send_raw_transaction(&raw).await.unwrap().tx_hash(),
        envelope.hash()
    );
    assert_eq!(
        provider
            .send_raw_transaction_sync(&raw)
            .await
            .unwrap()
            .transaction_hash,
        *envelope.hash()
    );
    for method in ["eth_sendRawTransaction", "eth_sendRawTransactionSync"] {
        let calls = server.calls(method);
        let actual: Bytes = serde_json::from_value(calls[0]["params"][0].clone()).unwrap();
        assert_eq!(actual.as_ref(), raw);
    }
}

#[tokio::test]
async fn presigned_envelope_path_uses_submission_encoding() {
    let server = Server::new(default_response);
    let provider = provider_builder().connect_client(server.client.clone());
    assert_eq!(
        provider.send_tx_envelope(signed()).await.unwrap().tx_hash(),
        signed().hash()
    );
    assert_eq!(
        submitted(&server.calls("eth_sendRawTransaction")[0]),
        signed()
    );
}

#[tokio::test]
async fn synchronous_wallet_and_raw_paths_preserve_receipt_type_and_hash() {
    let server = Server::new(default_response);
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    let first = provider.send_transaction_sync(complete()).await.unwrap();
    let second = provider.send_tx_envelope_sync(signed()).await.unwrap();
    assert_eq!(first.transaction_hash, *signed().hash());
    assert_eq!(first.inner.ty(), 0x40);
    assert_eq!(first, second);
    assert_eq!(server.calls("eth_sendRawTransactionSync").len(), 2);
    assert!(server.calls("eth_sendTransactionSync").is_empty());
}

#[tokio::test]
async fn wrong_rpc_transaction_hash_and_wrong_sync_receipt_are_errors() {
    for wrong_type in [false, true] {
        let server = Server::new(move |request| {
            if request["method"] == "eth_sendRawTransaction" {
                return Ok(json!(B256::ZERO));
            }
            if request["method"] == "eth_sendRawTransactionSync" {
                let mut result = receipt(&submitted(request));
                if wrong_type {
                    result["type"] = json!("0x2");
                } else {
                    result["transactionHash"] = json!(B256::ZERO);
                }
                return Ok(result);
            }
            default_response(request)
        });
        let provider = provider_builder().connect_client(server.client.clone());
        assert!(provider.send_tx_envelope(signed()).await.is_err());
        assert!(provider.send_tx_envelope_sync(signed()).await.is_err());
    }
}

#[tokio::test]
async fn invalid_native_envelopes_never_reach_rpc() {
    use alloy_consensus::Signed;
    use alloy_primitives::{Signature, U256};
    let server = Server::new(default_response);
    let provider = provider_builder().connect_client(server.client.clone());
    let tx = signed().as_monad().unwrap().tx().clone();
    let invalid_signature = TxEnvelope::Monad(Signed::new_unhashed(
        tx.clone(),
        MonadAuth::Ecdsa(Signature::new(U256::ZERO, U256::ZERO, false)),
    ));
    let low = *signed().signature().unwrap();
    let order = U256::from_str_radix(
        "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        16,
    )
    .unwrap();
    let high = TxEnvelope::from(tx.clone().into_signed(Signature::new(
        low.r(),
        order - low.s(),
        !low.v(),
    )));
    let mut invalid_fee = tx;
    invalid_fee.max_priority_fee_per_gas = invalid_fee.max_fee_per_gas + 1;
    let signature = signer()
        .sign_hash_sync(&invalid_fee.signature_hash())
        .unwrap();
    let invalid_fee = TxEnvelope::from(invalid_fee.into_signed(signature));
    for tx in [invalid_signature, high, invalid_fee] {
        assert!(provider.send_tx_envelope(tx.clone()).await.is_err());
        assert!(provider.send_tx_envelope_sync(tx).await.is_err());
    }
    assert!(server.calls("eth_sendRawTransaction").is_empty());
    assert!(server.calls("eth_sendRawTransactionSync").is_empty());
}

#[tokio::test]
async fn native_requests_without_a_wallet_never_use_node_managed_signing() {
    let server = Server::new(default_response);
    let provider = provider_builder().connect_client(server.client.clone());
    assert!(provider
        .send_transaction(complete())
        .await
        .unwrap_err()
        .to_string()
        .contains("local wallet"));
    assert!(provider
        .send_transaction_sync(complete())
        .await
        .unwrap_err()
        .to_string()
        .contains("local wallet"));
    assert!(server.calls("eth_sendTransaction").is_empty());
    assert!(server.calls("eth_sendTransactionSync").is_empty());
    assert!(server.calls("eth_sendRawTransaction").is_empty());
}

#[tokio::test]
async fn unknown_wallet_sender_is_rejected_without_submission() {
    let server = Server::new(default_response);
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    assert!(provider
        .send_transaction(complete().with_from(Address::with_last_byte(99)))
        .await
        .is_err());
    assert!(server.calls("eth_sendRawTransaction").is_empty());
}

#[tokio::test]
async fn ethereum_raw_bytes_are_forwarded_without_native_reinterpretation() {
    let server = Server::new(|request| {
        if request["method"] == "eth_sendRawTransaction" {
            return Ok(json!(B256::with_last_byte(9)));
        }
        default_response(request)
    });
    let provider = provider_builder().connect_client(server.client.clone());
    for bytes in [
        vec![0x02, 0xc0],
        vec![0x01, 0xc0],
        vec![0x03, 0xc0],
        vec![0x04, 0xc0],
        vec![0xc0],
    ] {
        let _ = provider.send_raw_transaction(&bytes).await.unwrap();
        let calls = server.calls("eth_sendRawTransaction");
        let actual: Bytes =
            serde_json::from_value(calls.last().unwrap()["params"][0].clone()).unwrap();
        assert_eq!(actual.as_ref(), bytes);
    }
}

#[tokio::test]
async fn typed_transaction_receipt_and_full_block_reads_keep_native_identity() {
    let server = Server::new(|request| {
        let tx = signed();
        match request["method"].as_str().unwrap() {
            "eth_getTransactionByHash" => Ok(transaction(&tx)),
            "eth_getTransactionReceipt" => Ok(receipt(&tx)),
            "eth_getBlockByNumber" => {
                let mut block = serde_json::to_value(<rpc::Block>::default()).unwrap();
                block["transactions"] = json!([transaction(&tx)]);
                block["hash"] = json!(B256::with_last_byte(1));
                block["number"] = json!("0x1");
                Ok(block)
            }
            _ => default_response(request),
        }
    });
    let provider = provider_builder().connect_client(server.client.clone());
    let tx = provider
        .get_transaction_by_hash(*signed().hash())
        .await
        .unwrap()
        .unwrap();
    assert_eq!(tx.inner.inner().ty(), 0x40);
    assert_eq!(tx.inner.inner().encoded_2718(), signed().encoded_2718());
    let receipt = provider
        .get_transaction_receipt(*signed().hash())
        .await
        .unwrap()
        .unwrap();
    assert_eq!(receipt.inner.ty(), 0x40);
    assert_eq!(receipt.transaction_hash, *signed().hash());
    let block = provider
        .get_block_by_number(1.into())
        .full()
        .await
        .unwrap()
        .unwrap();
    let included = block.transactions.as_transactions().unwrap();
    assert_eq!(included.len(), 1);
    assert_eq!(
        included[0].inner.inner().encoded_2718(),
        signed().encoded_2718()
    );
}

#[tokio::test]
async fn default_block_reaches_rpc_through_native_layer() {
    let server = Server::new(|request| match request["method"].as_str() {
        Some("eth_getBalance") => Ok(json!("0x7")),
        _ => default_response(request),
    });
    let provider = provider_builder()
        .with_default_block(alloy_eips::BlockNumberOrTag::Finalized.into())
        .connect_client(server.client.clone());
    assert_eq!(
        provider.get_balance(Address::ZERO).await.unwrap(),
        alloy_primitives::U256::from(7)
    );
    assert_eq!(server.calls("eth_getBalance")[0]["params"][1], "finalized");
}

#[tokio::test]
async fn unknown_request_type_cannot_be_submitted_or_rewritten() {
    use alloy_provider::{Identity, ProviderBuilder};
    // Exercise submission both directly and through the recommended fillers.
    let server = Server::new(default_response);
    let bare = ProviderBuilder::<Identity, Identity, monad_alloy::MonadNetwork>::default()
        .layer(monad_alloy::MonadLayer)
        .connect_client(server.client.clone());
    let filled = provider_builder().connect_client(server.client.clone());
    let mut request = complete();
    request.inner.transaction_type = Some(0x41);
    for provider in [bare.erased(), filled.erased()] {
        assert!(provider.send_transaction(request.clone()).await.is_err());
        assert!(provider
            .send_transaction_sync(request.clone())
            .await
            .is_err());
    }
    assert!(server.requests.lock().unwrap().is_empty());
}

#[tokio::test]
async fn explicit_legacy_wallet_send_fills_legacy_fees() {
    let server = Server::new(|request| match request["method"].as_str() {
        Some("eth_gasPrice") => Ok(json!("0x7")),
        _ => default_response(request),
    });
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    let request = MonadTransactionRequest::default()
        .with_type(monad_alloy::TxType::Legacy)
        .with_to(Address::ZERO)
        .with_nonce(1)
        .with_chain_id(20143);
    let pending = provider.send_transaction(request).await.unwrap();
    let tx = submitted(&server.calls("eth_sendRawTransaction")[0]);
    assert_eq!(tx.ty(), 0);
    assert_eq!(tx.gas_price(), Some(7));
    assert_eq!(pending.tx_hash(), tx.hash());
    assert!(server.calls("eth_feeHistory").is_empty());
}

#[tokio::test]
async fn pending_native_submission_resolves_the_canonical_receipt() {
    let server = Server::new(|request| match request["method"].as_str() {
        Some("eth_getTransactionReceipt") => Ok(receipt(&signed())),
        _ => default_response(request),
    });
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer()))
        .connect_client(server.client.clone());
    let pending = provider.send_transaction(complete()).await.unwrap();
    assert_eq!(
        pending.get_receipt().await.unwrap().transaction_hash,
        *signed().hash()
    );
}

#[tokio::test]
async fn native_submission_checks_the_sender_feature() {
    let server = Server::new(default_response);
    let provider = provider_builder().connect_client(server.client.clone());
    let base = signed().as_monad().unwrap().tx().clone();
    let with_sender = |sender: Address| {
        let mut tx = base.clone();
        tx.sender = Some(sender);
        let signature = signer().sign_hash_sync(&tx.signature_hash()).unwrap();
        TxEnvelope::from(tx.into_signed(signature))
    };
    // Validly signed, but SENDER names another account.
    let wrong = with_sender(Address::with_last_byte(2));
    assert!(provider.send_tx_envelope(wrong.clone()).await.is_err());
    assert!(provider.send_tx_envelope_sync(wrong).await.is_err());
    assert!(server.calls("eth_sendRawTransaction").is_empty());
    assert!(server.calls("eth_sendRawTransactionSync").is_empty());
    // SENDER naming the signer is submitted.
    let right = with_sender(signer().address());
    assert_eq!(
        provider
            .send_tx_envelope(right.clone())
            .await
            .unwrap()
            .tx_hash(),
        right.tx_hash()
    );
}

#[tokio::test]
async fn flex_auth_submissions_check_what_needs_no_verifier() {
    let fixture: Value = serde_json::from_str(include_str!(
        "../../../../test/data/monad_type40_flex_vectors.json"
    ))
    .unwrap();
    let decode = |vector: &Value| {
        let bytes = alloy_primitives::hex::decode(vector["submission"].as_str().unwrap()).unwrap();
        TxEnvelope::decode_submission(&bytes).unwrap()
    };
    let server = Server::new(default_response);
    let provider = provider_builder().connect_client(server.client.clone());
    for vector in fixture["vectors"].as_array().unwrap() {
        let tx = decode(vector);
        assert_eq!(
            provider
                .send_tx_envelope(tx.clone())
                .await
                .unwrap()
                .tx_hash(),
            tx.tx_hash()
        );
        assert_eq!(
            submitted(server.calls("eth_sendRawTransaction").last().unwrap()),
            tx
        );
    }
    let sent = server.calls("eth_sendRawTransaction").len();
    // SENDER must be the key's address; the node verifies the signature.
    let wrong = fixture["invalid"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["name"] == "wrong-sender")
        .unwrap();
    assert!(provider.send_tx_envelope(decode(wrong)).await.is_err());
    // A projection from the eth namespace has no key or signature to send.
    let flex = decode(&fixture["vectors"][0]);
    let object = serde_json::to_value(rpc::Transaction {
        inner: alloy_consensus::transaction::Recovered::new_unchecked(
            flex.clone(),
            flex.committed_sender().unwrap(),
        ),
        ..Default::default()
    })
    .unwrap();
    let projected: TxEnvelope = serde_json::from_value(object).unwrap();
    assert!(provider.send_tx_envelope(projected).await.is_err());
    assert_eq!(server.calls("eth_sendRawTransaction").len(), sent);
}
