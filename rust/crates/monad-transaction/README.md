# Monad transaction envelopes

`TxEnvelope` represents Ethereum transactions and the sender-paid, single-call Monad profile. A native CALL uses field keys `0x08` for the destination, `0x09` for the value and `0x0a` for calldata. An empty destination creates a contract. The optional access-list feature `0x04` has its own commitment even when its value is empty.

| Representation | Encoding |
| --- | --- |
| Canonical transaction | `0x40 ‖ RLP([chain_id, features])` |
| Raw RPC submission | `0x40 ‖ RLP([chain_id, features, []])` |
| Typed receipt | `0x40 ‖ RLP([status, cumulative_gas_used, logs_bloom, logs])` |

The transaction hash is Keccak-256 of the canonical bytes. The ECDSA signing digest uses the same representation with an empty list in place of the signature value. The receipt status is the EIP-658 boolean. The codec enforces uint64 chain IDs, nonces and gas limits, uint128 fee caps, and uint256 values and signature scalars.

Use `encoded_2718()` for commitments, `encode_submission()` for raw RPC input, and the RLP network codec for transactions embedded in lists. The raw-submission decoder reports the first unsupported feature of a structurally valid submission. This lets RPC return `-32010` for features this profile does not support while enforcing the complete CALL and empty auxiliary data on the supported profile.

The optional SENDER feature `0x0c` names the sending account. It follows the fees, stays in the ECDSA signing digest, and must equal the recovered signer. Use `TxEnvelope::authenticate()` to get a transaction's sender: it applies that rule and the EIP-2 low-`s` rule, and `SignerRecoverable` on `TxEnvelope` uses it too. A caller that recovers the signer itself, for example with libsecp256k1, checks it with `TxEnvelope::authenticate_recovered()`. Wallet signing goes through alloy's ECDSA `Signed<TxMonad>`, whose recovery ignores SENDER, so check its result with `TxMonad::check_sender()`; the envelope's `Signed<TxMonad, MonadAuth>` has no such recovery. RPC objects show SENDER only as `from`, so the JSON decoder checks the claimed hash with and without it; JSON without `from`, such as a bare envelope's own, cannot carry SENDER.

The public `monad-rpc` transaction and full-block responses project absent access and authorization lists to empty arrays. The serializer for `monad_transaction::rpc::Transaction` preserves the signed access-list presence and omits the native authorization list. Its decoder accepts both representations and uses the canonical hash to distinguish an absent access list from an explicitly signed empty list. Bare `TxEnvelope` JSON must match its signed fields exactly.

Activation is governed by the execution revision. Build producers and readers against the same event schema.

FLEX_AUTH (`0x0b`) authenticates with a post-quantum signature: `[scheme_id, pp, auth_data]`, with ML-DSA-65 (`0x01`) and SLH-DSA-SHA2-128s (`0x02`). It replaces the ECDSA signature, requires SENDER, and signs the transaction with `auth_data` emptied. `MonadAuth` holds the one authentication a native transaction carries. Verification is C++, shared with execution, so `TxEnvelope::authenticate_with()` takes a `FlexVerifier`; consensus passes `monad_flex_auth::Verifier`. `TxMonad::check_flex_sender()` runs the checks that need no verifier: a known scheme, exact lengths, and SENDER equal to `keccak256(scheme_id || pp)[12:]` (`flex::address`). `committed_sender()` reads the sender of a transaction from an already authenticated block. RPC objects show `v`, `r`, `s` and `yParity` as zero and omit the key and signature, so they decode into `MonadAuth::Projected`, which keeps the claimed hash but cannot be authenticated or re-encoded. `0x05`, `0x0d` and unknown keys still return `-32010`.
