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

use alloy_consensus::{transaction::RlpEcdsaEncodableTx, SignableTransaction, Signed, Transaction};
use alloy_eips::{eip2930::AccessList, eip7702::SignedAuthorization, Typed2718};
use alloy_primitives::{Bytes, Signature, TxKind, B256, U256};
use alloy_rlp::{BufMut, Decodable, Encodable, Error, Header};
use serde::{Deserialize, Serialize};

use crate::{SubmissionDecodeError, MONAD_TX_TYPE};

/// The baseline cleartext, single-call, sender-paid universal transaction profile.
/// An absent access-list feature and an explicitly empty feature have different hashes.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TxMonad {
    #[serde(with = "quantity")]
    pub chain_id: u64,
    #[serde(with = "quantity")]
    pub nonce: u64,
    #[serde(rename = "gas", alias = "gasLimit", with = "quantity")]
    pub gas_limit: u64,
    #[serde(with = "quantity_u128")]
    pub max_priority_fee_per_gas: u128,
    #[serde(with = "quantity_u128")]
    pub max_fee_per_gas: u128,
    pub to: TxKind,
    pub value: U256,
    pub input: Bytes,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub access_list: Option<AccessList>,
}

pub(crate) fn list(payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(payload.len() + 9);
    Header {
        list: true,
        payload_length: payload.len(),
    }
    .encode(&mut out);
    out.extend_from_slice(payload);
    out
}

fn list_header(payload_length: usize) -> Header {
    Header {
        list: true,
        payload_length,
    }
}

// All baseline feature and CALL keys occupy one RLP byte.
fn entry_header(value_len: usize) -> Header {
    list_header(1 + value_len)
}

fn encode_entry(key: u8, value: &impl Encodable, out: &mut dyn BufMut) {
    entry_header(value.length()).encode(out);
    out.put_u8(key);
    value.encode(out);
}

fn begin_list_entry(key: u8, value: &Header, out: &mut dyn BufMut) {
    entry_header(value.length_with_payload()).encode(out);
    out.put_u8(key);
    value.encode(out);
}

struct NativeHeaders {
    call: Header,
    signature: Header,
    fees: Header,
    features: Header,
    body: Header,
}

pub(crate) fn finish(buf: &[u8]) -> alloy_rlp::Result<()> {
    if buf.is_empty() {
        Ok(())
    } else {
        Err(Error::UnexpectedLength)
    }
}

/// Return a feature's bounded payload. No nested decoder may consume its parent's suffix.
fn entry<'a>(buf: &mut &'a [u8], previous: &mut u8) -> alloy_rlp::Result<(u8, &'a [u8])> {
    let mut pair = Header::decode_bytes(buf, true)?;
    let key = Header::decode_bytes(&mut pair, false)?;
    if key.len() != 1 || key[0] <= *previous {
        return Err(Error::Custom(
            "feature keys must be unique ascending single bytes",
        ));
    }
    *previous = key[0];
    Ok((key[0], pair))
}

// Future feature values are opaque, but must be exactly one well-formed RLP item.
// Walk nested lists iteratively so that depth cannot exhaust the call stack.
fn skip_feature_value(value: &mut &[u8]) -> alloy_rlp::Result<()> {
    let header = Header::decode(value)?;
    let (mut children, rest) = value.split_at(header.payload_length);
    *value = rest;
    if header.list {
        let mut siblings = Vec::new();
        loop {
            if children.is_empty() {
                let Some(next) = siblings.pop() else { break };
                children = next;
            }
            let child = Header::decode(&mut children)?;
            let (payload, rest) = children.split_at(child.payload_length);
            children = rest;
            if child.list && !payload.is_empty() {
                if !rest.is_empty() {
                    siblings.push(rest);
                }
                children = payload;
            }
        }
    }
    Ok(())
}

impl TxMonad {
    fn headers(&self, signature: Option<&Signature>, submission: bool) -> NativeHeaders {
        let entry_len = |n| entry_header(n).length_with_payload();
        let call = list_header(
            entry_len(self.to.length())
                + entry_len(self.value.length())
                + entry_len(self.input.length()),
        );
        let signature = list_header(signature.map_or(0, |sig| 1 + sig.rlp_rs_len()));
        let fees =
            list_header(self.max_priority_fee_per_gas.length() + self.max_fee_per_gas.length());
        let features = list_header(
            entry_len(self.nonce.length())
                + entry_len(self.gas_limit.length())
                + entry_len(call.length_with_payload())
                + self
                    .access_list
                    .as_ref()
                    .map_or(0, |list| entry_len(list.length()))
                + entry_len(signature.length_with_payload())
                + entry_len(fees.length_with_payload()),
        );
        let body = list_header(
            self.chain_id.length() + features.length_with_payload() + usize::from(submission),
        );
        NativeHeaders {
            call,
            signature,
            fees,
            features,
            body,
        }
    }

    fn encode_fields(
        &self,
        headers: &NativeHeaders,
        signature: Option<&Signature>,
        out: &mut dyn BufMut,
    ) {
        self.chain_id.encode(out);
        headers.features.encode(out);
        encode_entry(1, &self.nonce, out);
        encode_entry(2, &self.gas_limit, out);
        begin_list_entry(3, &headers.call, out);
        encode_entry(8, &self.to, out);
        encode_entry(9, &self.value, out);
        encode_entry(10, &self.input, out);
        if let Some(list) = &self.access_list {
            encode_entry(4, list, out);
        }
        begin_list_entry(6, &headers.signature, out);
        if let Some(sig) = signature {
            sig.write_rlp_vrs(out, sig.v());
        }
        begin_list_entry(7, &headers.fees, out);
        self.max_priority_fee_per_gas.encode(out);
        self.max_fee_per_gas.encode(out);
    }

    /// Encode the RPC-only wrapper. The auxiliary data is always an empty list.
    pub fn encode_submission(&self, signature: &Signature) -> Vec<u8> {
        let headers = self.headers(Some(signature), true);
        let mut out = Vec::with_capacity(1 + headers.body.length_with_payload());
        out.put_u8(MONAD_TX_TYPE);
        headers.body.encode(&mut out);
        self.encode_fields(&headers, Some(signature), &mut out);
        out.put_u8(alloy_rlp::EMPTY_LIST_CODE);
        out
    }

    /// Decode one bounded canonical body, or the RPC-only three-field body.
    /// Unknown features are not executable in this profile and fail closed.
    pub(crate) fn decode_body(
        buf: &mut &[u8],
        submission: bool,
    ) -> Result<Signed<Self>, SubmissionDecodeError> {
        let mut body = Header::decode_bytes(buf, true)?;
        let chain_id = u64::decode(&mut body)?;
        let mut features = Header::decode_bytes(&mut body, true)?;
        let mut auxiliary = if submission {
            Header::decode_bytes(&mut body, true)?
        } else {
            &[]
        };
        finish(body)?;

        let mut tx = Self {
            chain_id,
            ..Self::default()
        };
        let mut signature = None;
        let mut previous = 0;
        let mut present = 0u8;
        let mut call_fields = 0;
        let mut unsupported = None;
        while !features.is_empty() {
            let (key, mut value) = entry(&mut features, &mut previous)?;
            match key {
                1 => tx.nonce = u64::decode(&mut value)?,
                2 => tx.gas_limit = u64::decode(&mut value)?,
                3 => {
                    let mut call = Header::decode_bytes(&mut value, true)?;
                    let mut call_previous = 0;
                    while !call.is_empty() {
                        let (key, mut field) = entry(&mut call, &mut call_previous)?;
                        match key {
                            8 => tx.to = TxKind::decode(&mut field)?,
                            9 => tx.value = U256::decode(&mut field)?,
                            10 => tx.input = Bytes::decode(&mut field)?,
                            _ => return Err(Error::Custom("unknown call field").into()),
                        }
                        finish(field)?;
                        call_fields += 1;
                    }
                }
                4 => tx.access_list = Some(AccessList::decode(&mut value)?),
                6 => {
                    let mut sig = Header::decode_bytes(&mut value, true)?;
                    let parity = u8::decode(&mut sig)?;
                    if parity > 1 {
                        return Err(Error::Custom("invalid signature parity").into());
                    }
                    let r = U256::decode(&mut sig)?;
                    let s = U256::decode(&mut sig)?;
                    finish(sig)?;
                    signature = Some(Signature::new(r, s, parity != 0));
                }
                7 => {
                    let mut fees = Header::decode_bytes(&mut value, true)?;
                    tx.max_priority_fee_per_gas = u128::decode(&mut fees)?;
                    tx.max_fee_per_gas = u128::decode(&mut fees)?;
                    finish(fees)?;
                }
                _ => {
                    skip_feature_value(&mut value)?;
                    finish(value)?;
                    unsupported.get_or_insert(key);
                    continue;
                }
            }
            present |= 1 << key;
            finish(value)?;
        }
        if let Some(key) = unsupported {
            // Future features can supply encrypted CALL fields or carry auxiliary witnesses.
            let mut previous = 0;
            while !auxiliary.is_empty() {
                let (_, mut value) = entry(&mut auxiliary, &mut previous)?;
                skip_feature_value(&mut value)?;
                finish(value)?;
            }
            return Err(SubmissionDecodeError::UnsupportedFeature(key));
        }
        finish(auxiliary)?;
        if present & 0xce != 0xce {
            return Err(Error::Custom("missing baseline feature").into());
        }
        if call_fields != 3 {
            return Err(Error::Custom("missing call field").into());
        }
        Ok(tx.into_signed(signature.ok_or(Error::Custom("missing sender signature"))?))
    }
}

impl Typed2718 for TxMonad {
    fn ty(&self) -> u8 {
        MONAD_TX_TYPE
    }
}

impl Transaction for TxMonad {
    fn chain_id(&self) -> Option<u64> {
        Some(self.chain_id)
    }
    fn nonce(&self) -> u64 {
        self.nonce
    }
    fn gas_limit(&self) -> u64 {
        self.gas_limit
    }
    fn gas_price(&self) -> Option<u128> {
        None
    }
    fn max_fee_per_gas(&self) -> u128 {
        self.max_fee_per_gas
    }
    fn max_priority_fee_per_gas(&self) -> Option<u128> {
        Some(self.max_priority_fee_per_gas)
    }
    fn max_fee_per_blob_gas(&self) -> Option<u128> {
        None
    }
    fn priority_fee_or_price(&self) -> u128 {
        self.max_priority_fee_per_gas
    }
    fn effective_gas_price(&self, base_fee: Option<u64>) -> u128 {
        alloy_eips::eip1559::calc_effective_gas_price(
            self.max_fee_per_gas,
            self.max_priority_fee_per_gas,
            base_fee,
        )
    }
    fn is_dynamic_fee(&self) -> bool {
        true
    }
    fn kind(&self) -> TxKind {
        self.to
    }
    fn is_create(&self) -> bool {
        self.to.is_create()
    }
    fn value(&self) -> U256 {
        self.value
    }
    fn input(&self) -> &Bytes {
        &self.input
    }
    fn access_list(&self) -> Option<&AccessList> {
        self.access_list.as_ref()
    }
    fn blob_versioned_hashes(&self) -> Option<&[B256]> {
        None
    }
    fn authorization_list(&self) -> Option<&[SignedAuthorization]> {
        None
    }
}

impl SignableTransaction<Signature> for TxMonad {
    fn set_chain_id(&mut self, chain_id: u64) {
        self.chain_id = chain_id;
    }
    fn encode_for_signing(&self, out: &mut dyn BufMut) {
        out.put_u8(MONAD_TX_TYPE);
        let headers = self.headers(None, false);
        headers.body.encode(out);
        self.encode_fields(&headers, None, out);
    }
    fn payload_len_for_signature(&self) -> usize {
        1 + self.headers(None, false).body.length_with_payload()
    }
}

impl RlpEcdsaEncodableTx for TxMonad {
    fn rlp_encoded_fields_length(&self) -> usize {
        self.headers(None, false).body.payload_length
    }
    fn rlp_encode_fields(&self, out: &mut dyn BufMut) {
        self.encode_fields(&self.headers(None, false), None, out);
    }
    fn rlp_header_signed(&self, signature: &Signature) -> Header {
        self.headers(Some(signature), false).body
    }
    fn rlp_encode_signed(&self, signature: &Signature, out: &mut dyn BufMut) {
        let headers = self.headers(Some(signature), false);
        headers.body.encode(out);
        self.encode_fields(&headers, Some(signature), out);
    }
}

pub(crate) mod quantity {
    use alloy_primitives::U64;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<S: Serializer>(value: &u64, serializer: S) -> Result<S::Ok, S::Error> {
        U64::from(*value).serialize(serializer)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u64, D::Error> {
        Ok(U64::deserialize(deserializer)?.to())
    }
}

mod quantity_u128 {
    use alloy_primitives::U128;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<S: Serializer>(value: &u128, serializer: S) -> Result<S::Ok, S::Error> {
        U128::from(*value).serialize(serializer)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u128, D::Error> {
        Ok(U128::deserialize(deserializer)?.to())
    }
}
