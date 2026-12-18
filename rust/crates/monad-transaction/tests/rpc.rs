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

use alloy_eips::Encodable2718;
use alloy_primitives::{Address, Bloom, B256};
use monad_transaction::rpc::TransactionReceipt;
use serde_json::{json, Value};

fn receipt(transaction_type: u8) -> Value {
    json!({
        "type": format!("{transaction_type:#x}"),
        "status": "0x1",
        "cumulativeGasUsed": "0x5208",
        "logsBloom": Bloom::ZERO,
        "logs": [],
        "transactionHash": B256::repeat_byte(1),
        "gasUsed": "0x5208",
        "from": Address::repeat_byte(2),
    })
}

#[test]
fn native_rpc_receipts_require_status_and_legacy_receipts_accept_a_root() {
    let mut value = receipt(0x40);
    for (status, success) in [("0x0", false), ("0x1", true)] {
        value["status"] = json!(status);
        let decoded: TransactionReceipt = serde_json::from_value(value.clone()).unwrap();
        assert_eq!(decoded.inner.is_success(), success);
        let mut standard = monad_transaction::ReceiptEnvelope::from_status(
            monad_transaction::TxType::Eip1559,
            success,
            21000,
            vec![],
            Bloom::ZERO,
        )
        .encoded_2718();
        standard[0] = 0x40;
        assert_eq!(
            decoded
                .inner
                .clone()
                .into_primitives_receipt()
                .encoded_2718(),
            standard
        );
        assert_eq!(serde_json::to_value(decoded).unwrap()["status"], status);
    }

    value.as_object_mut().unwrap().remove("status");
    assert!(serde_json::from_value::<TransactionReceipt>(value.clone()).is_err());
    value["root"] = json!(B256::repeat_byte(3));
    assert!(serde_json::from_value::<TransactionReceipt>(value.clone()).is_err());
    value["status"] = json!("0x2");
    assert!(serde_json::from_value::<TransactionReceipt>(value.clone()).is_err());
    value.as_object_mut().unwrap().remove("status");
    value["type"] = json!("0x0");
    let legacy: TransactionReceipt = serde_json::from_value(value.clone()).unwrap();
    assert_eq!(serde_json::to_value(legacy).unwrap()["root"], value["root"]);
}

#[test]
fn receipt_price_defaults_only_missing_or_null_to_zero() {
    for transaction_type in [0, 1, 2, 3, 4, 0x40] {
        for field in [None, Some("effectiveGasPrice"), Some("gasPrice")] {
            let mut value = receipt(transaction_type);
            if let Some(field) = field {
                value[field] = Value::Null;
            }
            let decoded: TransactionReceipt = serde_json::from_value(value).unwrap();
            assert_eq!(decoded.effective_gas_price, 0);
            let encoded = serde_json::to_value(decoded).unwrap();
            assert_eq!(encoded["effectiveGasPrice"], "0x0");
            assert!(encoded.get("gasPrice").is_none());
        }
    }
}

#[test]
fn receipt_price_alias_and_canonical_field_preserve_uint128() {
    for transaction_type in [0, 1, 2, 3, 4, 0x40] {
        for field in ["effectiveGasPrice", "gasPrice"] {
            for price in [0, 1, u128::MAX] {
                let mut value = receipt(transaction_type);
                value[field] = json!(format!("{price:#x}"));
                let decoded: TransactionReceipt = serde_json::from_value(value).unwrap();
                assert_eq!(decoded.effective_gas_price, price);
                let encoded = serde_json::to_value(decoded).unwrap();
                assert_eq!(encoded["effectiveGasPrice"], format!("{price:#x}"));
                assert!(encoded.get("gasPrice").is_none());
                let roundtrip: TransactionReceipt = serde_json::from_value(encoded).unwrap();
                assert_eq!(roundtrip.effective_gas_price, price);
            }
        }
    }
}

#[test]
fn receipt_price_rejects_invalid_quantities_and_duplicate_aliases() {
    for transaction_type in [0, 1, 2, 3, 4, 0x40] {
        for field in ["effectiveGasPrice", "gasPrice"] {
            for invalid in [
                json!(false),
                json!([]),
                json!({}),
                json!("garbage"),
                json!(-1),
                json!("-0x1"),
                json!(format!("0x1{}", "0".repeat(32))),
                json!(format!("0x1{}", "0".repeat(64))),
            ] {
                let mut value = receipt(transaction_type);
                value[field] = invalid;
                assert!(
                    serde_json::from_value::<TransactionReceipt>(value.clone()).is_err(),
                    "{value}"
                );
            }
        }
        for price in [Value::Null, json!("0x1")] {
            let mut value = receipt(transaction_type);
            value["effectiveGasPrice"] = price.clone();
            value["gasPrice"] = price;
            assert!(serde_json::from_value::<TransactionReceipt>(value).is_err());
        }
    }
}
