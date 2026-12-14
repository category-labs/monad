# Monad Alloy client

`MonadNetwork`, `MonadTransactionRequest` and `provider_builder()` connect Alloy wallets and providers to a node serving universal transactions. Enable the `reqwest` feature for HTTP, or `reqwest-rustls-tls` for HTTPS. The example uses the built-in devnet. A node accepts type `0x40` when its execution revision reaches `MONAD_NEXT`.

```no_run
use alloy_network::{EthereumWallet, TransactionBuilder};
use alloy_primitives::U256;
use alloy_provider::Provider;
use alloy_signer_local::PrivateKeySigner;
use monad_alloy::{provider_builder, MonadTransactionRequest};

# #[cfg(not(feature = "reqwest"))]
# fn main() {}
# #[cfg(feature = "reqwest")]
#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let signer: PrivateKeySigner = std::env::var("PRIVATE_KEY")?.parse()?;
    let provider = provider_builder()
        .wallet(EthereumWallet::from(signer))
        .connect_http(std::env::var("RPC_URL")?.parse()?);

    let request = MonadTransactionRequest::native()
        .with_chain_id(20143)
        .with_to(std::env::var("RECIPIENT")?.parse()?)
        .with_value(U256::from(1));
    let receipt = provider.send_transaction(request).await?.get_receipt().await?;
    println!("{}", receipt.transaction_hash);
    Ok(())
}
```

## Post-quantum accounts

With the `post-quantum` feature, `MlDsa65Signer` (ML-DSA-65, through aws-lc) and `SlhDsaSha2128sSigner` (SLH-DSA-SHA2-128s, through RustCrypto's `slh-dsa`) sign universal transactions with `FLEX_AUTH`. A `MonadWallet` holds them next to ECDSA keys. For a `FLEX_AUTH` key it sets `SENDER` to the key's address, `keccak256(scheme_id ‖ pp)[12:]`, and attaches the scheme, the key and the signature. Other `FlexSigner` implementations, such as remote signers, plug in the same way.

```no_run
# #[cfg(not(all(feature = "reqwest", feature = "post-quantum")))]
# fn main() {}
# #[cfg(all(feature = "reqwest", feature = "post-quantum"))]
#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    use alloy_network::TransactionBuilder;
    use alloy_primitives::U256;
    use alloy_provider::Provider;
    use monad_alloy::{
        provider_builder, FlexSigner, MlDsa65Signer, MonadTransactionRequest, MonadWallet,
    };

    let signer = MlDsa65Signer::random()?;
    println!("fund {}", signer.address());
    let provider = provider_builder()
        .wallet(MonadWallet::from_flex_signer(signer))
        .connect_http(std::env::var("RPC_URL")?.parse()?);

    let request = MonadTransactionRequest::native()
        .with_chain_id(20143)
        .with_to(std::env::var("RECIPIENT")?.parse()?)
        .with_value(U256::from(1));
    let receipt = provider.send_transaction(request).await?.get_receipt().await?;
    println!("{}", receipt.transaction_hash);
    Ok(())
}
```

A node accepts `FLEX_AUTH` once its revision activates flexible authentication. Authentication costs no gas, so estimates do not depend on the scheme. A `FLEX_AUTH` transaction carries its key and signature: about 5.3 KB for ML-DSA-65 and 7.9 KB for SLH-DSA-SHA2-128s. Keys come from a seed or the system's random source; deriving them from a mnemonic is not defined yet.

Wallet sends and signed-envelope sends construct the three-field submission wrapper and verify the returned canonical hash. Raw sends take the bytes supplied by the caller. Use `TxEnvelope::encode_submission()` for those methods.

Transaction lookups and full-block reads return standard Ethereum transaction fields. A native receipt carries an EIP-658 status, cumulative gas used, logs bloom and logs. See the `monad-transaction` crate for the wire encodings and `cargo run -p monad-alloy --features reqwest --example inspect -- RPC_URL TRANSACTION_HASH` for reading a transaction and its receipt.
