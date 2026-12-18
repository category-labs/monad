# Rust workspace

This workspace connects Rust consumers to the execution client and provides shared transaction types for consensus, RPC and clients. Execution gates admission on the `MONAD_NEXT` revision. The built-in devnet activates at timestamp zero. Mainnet, testnet and Hive have no scheduled activation.

| Crate | Use |
| --- | --- |
| [monad-build](crates/monad-build/) and [monad-cxx](crates/monad-cxx/) | Build and link the native execution libraries and their C interfaces. |
| [monad-triedb](crates/monad-triedb/) and [monad-ethcall](crates/monad-ethcall/) | Read execution state and simulate EVM calls. |
| [monad-statesync](crates/monad-statesync/) and [monad-statesync-version](crates/monad-statesync-version/) | Access state synchronization and its protocol versions. |
| [monad-event-ring](crates/monad-event-ring/) | Read live event rings and recorded snapshots. |
| [monad-transaction](crates/monad-transaction/) | Encode, sign and recover transactions, decode four-field receipts, and read RPC transaction objects. |
| [monad-alloy](crates/monad-alloy/) | Use Alloy wallets, providers and fillers to submit transactions and read blocks. |
| [monad-exec-events](crates/monad-exec-events/) | Read execution events, including signed access-list presence and the canonical transaction hash. |

From this directory, run `cargo test --locked -p monad-transaction -p monad-alloy` for codec and provider tests. On Linux, run `cargo test --locked -p monad-exec-events --features alloy` for event reconstruction.


Execution and live event readers must use the same schema fingerprint before native transactions activate. The schema inputs live in `category/execution/ctypes/v1`. From the repository root, run `python3 /path/to/cg-ctypes -s category/execution/ctypes/v1 --print-schema-hash` to verify the fingerprint. To regenerate the C definitions and metadata, replace `--print-schema-hash` with `c -p . -fclang-format-19`. Use the [cg-ctypes generator and its adjacent modules](https://github.com/category-labs/monad/tree/90ffde23d3e25d8bca54096d48e0618aee5cfcd3/util/ctypes/codegen).
