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

use alloy_consensus::{
    transaction::{RlpEcdsaEncodableTx, TxHashable},
    SignableTransaction, Signed, Transaction,
};
use alloy_eips::{eip2930::AccessList, eip7702::SignedAuthorization, Typed2718};
use alloy_primitives::{keccak256, Address, Bytes, Signature, TxHash, TxKind, B256, U256, U64};
use alloy_rlp::{BufMut, Decodable, Encodable, Error, Header};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{
    flex::{self, FlexAuth, FlexVerifier},
    AuthError, SubmissionDecodeError, MONAD_TX_TYPE,
};

const FEATURE_NONCE: u8 = 0x01;
const FEATURE_GAS_LIMIT: u8 = 0x02;
const FEATURE_CALL: u8 = 0x03;
const FEATURE_ACCESS_LIST: u8 = 0x04;
const FEATURE_SIGNATURE: u8 = 0x06;
const FEATURE_FEES: u8 = 0x07;
const CALL_DESTINATION: u8 = 0x08;
const CALL_VALUE: u8 = 0x09;
const CALL_DATA: u8 = 0x0a;
const FEATURE_FLEX_AUTH: u8 = 0x0b;
const FEATURE_SENDER: u8 = 0x0c;
// The authentication, the ECDSA signature or FLEX_AUTH, is required too.
const REQUIRED_FEATURES: u32 =
    (1 << FEATURE_NONCE) | (1 << FEATURE_GAS_LIMIT) | (1 << FEATURE_CALL) | (1 << FEATURE_FEES);

/// The baseline cleartext, single-call, sender-paid universal transaction profile.
/// An absent access-list feature and an explicitly empty feature have different hashes.
///
/// alloy's recovery for `Signed<TxMonad>` (`Signed::recover_signer` and `SignerRecoverable`)
/// ignores the SENDER feature. Authenticate through [`crate::TxEnvelope::authenticate`], or check
/// a signer recovered that way with [`TxMonad::check_sender`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TxMonad {
    #[serde(with = "alloy_serde::quantity")]
    pub chain_id: u64,
    #[serde(with = "alloy_serde::quantity")]
    pub nonce: u64,
    #[serde(rename = "gas", alias = "gasLimit", with = "alloy_serde::quantity")]
    pub gas_limit: u64,
    #[serde(with = "alloy_serde::quantity")]
    pub max_priority_fee_per_gas: u128,
    #[serde(with = "alloy_serde::quantity")]
    pub max_fee_per_gas: u128,
    pub to: TxKind,
    pub value: U256,
    pub input: Bytes,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub access_list: Option<AccessList>,
    /// The SENDER feature (0x0c): the account the transaction declares as its sender. Required with
    /// FLEX_AUTH.
    /// Authentication must produce exactly this address. RPC objects carry it only as `from`, so
    /// the JSON of a bare envelope omits it and does not decode back to the same transaction: use
    /// the EIP-2718 encoding, or `rpc::Transaction`, to round-trip a SENDER transaction.
    #[serde(skip)]
    pub sender: Option<Address>,
}

/// How a type 0x40 transaction authenticates its sender: the ECDSA signature feature (`0x06`) or
/// FLEX_AUTH (`0x0b`), never both.
///
/// `Projected` is a flexibly authenticated transaction read from the eth namespace, which shows
/// `v`, `r`, `s` and `yParity` as zero and omits the scheme, the key and the signature. It keeps
/// the claimed hash and takes SENDER from `from`; it cannot be authenticated, and it encodes
/// FLEX_AUTH as an empty list, which no decoder accepts. `debug_getRawTransaction` returns the
/// canonical bytes. Without a hash to check, an `accessList: []` decodes as an empty list,
/// although the transaction may have had none.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MonadAuth {
    Ecdsa(Signature),
    Flex(FlexAuth),
    Projected,
}

impl MonadAuth {
    /// The ECDSA signature, if this is one.
    pub const fn as_ecdsa(&self) -> Option<&Signature> {
        match self {
            Self::Ecdsa(signature) => Some(signature),
            _ => None,
        }
    }

    /// The FLEX_AUTH value, if this is one.
    pub const fn as_flex(&self) -> Option<&FlexAuth> {
        match self {
            Self::Flex(flex) => Some(flex),
            _ => None,
        }
    }
}

impl From<Signature> for MonadAuth {
    fn from(signature: Signature) -> Self {
        Self::Ecdsa(signature)
    }
}

impl From<FlexAuth> for MonadAuth {
    fn from(flex: FlexAuth) -> Self {
        Self::Flex(flex)
    }
}

// RPC objects show the ECDSA signature fields; flexible authentication shows them as zero.
impl Serialize for MonadAuth {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Ecdsa(signature) => signature.serialize(serializer),
            Self::Flex(_) | Self::Projected => {
                Signature::new(U256::ZERO, U256::ZERO, false).serialize(serializer)
            }
        }
    }
}

impl MonadAuth {
    /// A zero `r`, `s` and parity is never a valid ECDSA signature, so it marks a projected
    /// transaction. Any other signature is ECDSA, whose encoding the caller can check against the
    /// claimed hash.
    fn from_signature_parts(r: U256, s: U256, y_parity: bool) -> Self {
        if r.is_zero() && s.is_zero() && !y_parity {
            Self::Projected
        } else {
            Self::Ecdsa(Signature::new(r, s, y_parity))
        }
    }
}

// The eth namespace shows a FLEX_AUTH transaction with v, r, s and yParity all zero. A type 0x40
// signature's parity is 0 or 1, given as `yParity`, `v` or both, which must then agree. alloy's
// parser ignores `v` beside `yParity` and reads legacy and EIP-155 values of `v`, either of which
// could pass a nonzero signature off as a projection, so JSON is parsed here.
impl<'de> Deserialize<'de> for MonadAuth {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        use serde::de::Error as _;

        if !deserializer.is_human_readable() {
            let signature = Signature::deserialize(deserializer)?;
            return Ok(Self::from_signature_parts(
                signature.r(),
                signature.s(),
                signature.v(),
            ));
        }

        #[derive(Deserialize)]
        struct Fields {
            r: U256,
            s: U256,
            #[serde(default, rename = "yParity")]
            y_parity: Option<U64>,
            #[serde(default)]
            v: Option<U64>,
        }
        let Fields { r, s, y_parity, v } = Fields::deserialize(deserializer)?;
        let parity = match (y_parity, v) {
            (Some(y_parity), Some(v)) if y_parity != v => {
                return Err(D::Error::custom("v and yParity disagree"));
            }
            (Some(parity), _) | (None, Some(parity)) => parity,
            (None, None) => return Err(D::Error::custom("missing `yParity` or `v`")),
        };
        let y_parity = match parity.to::<u64>() {
            0 => false,
            1 => true,
            _ => return Err(D::Error::custom("a type 0x40 signature's parity is 0 or 1")),
        };
        Ok(Self::from_signature_parts(r, s, y_parity))
    }
}

/// What fills the authentication slot of an encoding.
#[derive(Clone, Copy)]
enum AuthField<'a> {
    /// The ECDSA signing form: `0x06` with an empty list.
    EcdsaSigning,
    Ecdsa(&'a Signature),
    /// The FLEX_AUTH signing form: `0x0b` with the signature emptied.
    FlexSigning {
        scheme_id: u8,
        pp: &'a [u8],
    },
    Flex(&'a FlexAuth),
    /// A projected transaction: `0x0b` with an empty list.
    Projected,
}

impl<'a> AuthField<'a> {
    fn of(auth: &'a MonadAuth) -> Self {
        match auth {
            MonadAuth::Ecdsa(signature) => Self::Ecdsa(signature),
            MonadAuth::Flex(flex) => Self::Flex(flex),
            MonadAuth::Projected => Self::Projected,
        }
    }

    fn is_ecdsa(self) -> bool {
        matches!(self, Self::EcdsaSigning | Self::Ecdsa(_))
    }

    fn payload_length(self) -> usize {
        match self {
            Self::EcdsaSigning | Self::Projected => 0,
            Self::Ecdsa(signature) => 1 + signature.rlp_rs_len(),
            Self::FlexSigning { scheme_id, pp } => scheme_id.length() + pp.length() + 1,
            Self::Flex(flex) => {
                flex.scheme_id.length() + flex.pp.length() + flex.auth_data.length()
            }
        }
    }

    fn encode_payload(self, out: &mut dyn BufMut) {
        match self {
            Self::EcdsaSigning | Self::Projected => {}
            Self::Ecdsa(signature) => signature.write_rlp_vrs(out, signature.v()),
            Self::FlexSigning { scheme_id, pp } => {
                scheme_id.encode(out);
                pp.encode(out);
                out.put_u8(alloy_rlp::EMPTY_STRING_CODE);
            }
            Self::Flex(flex) => {
                flex.scheme_id.encode(out);
                flex.pp.encode(out);
                flex.auth_data.encode(out);
            }
        }
    }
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
    debug_assert!((1..=0x7f).contains(&key));
    entry_header(value.length()).encode(out);
    out.put_u8(key);
    value.encode(out);
}

fn begin_list_entry(key: u8, value: &Header, out: &mut dyn BufMut) {
    debug_assert!((1..=0x7f).contains(&key));
    entry_header(value.length_with_payload()).encode(out);
    out.put_u8(key);
    value.encode(out);
}

struct NativeHeaders {
    access_list_len: Option<usize>,
    call: Header,
    auth: Header,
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
    /// Check an ECDSA signer recovered from this transaction against its SENDER feature, which
    /// must name that signer when present, and return the sender.
    pub fn check_sender(&self, recovered: Address) -> Result<Address, AuthError> {
        match self.sender {
            Some(declared) if declared != recovered => Err(AuthError::SenderMismatch {
                declared,
                recovered,
            }),
            _ => Ok(recovered),
        }
    }

    /// Check what FLEX_AUTH authentication needs no verifier for, and return SENDER: the scheme
    /// is known, the key and signature have its lengths, and SENDER is the key's address. A pool
    /// runs these cheap checks before the account checks, and verifies only afterwards.
    pub fn check_flex_sender(&self, auth: &FlexAuth) -> Result<Address, AuthError> {
        let declared = self.sender.ok_or(AuthError::MissingSender)?;
        let (pp_len, auth_data_len) =
            flex::scheme_lengths(auth.scheme_id).ok_or(AuthError::UnknownScheme(auth.scheme_id))?;
        if auth.pp.len() != pp_len || auth.auth_data.len() != auth_data_len {
            return Err(AuthError::InvalidAuthLength {
                scheme_id: auth.scheme_id,
            });
        }
        let derived = flex::address(auth.scheme_id, &auth.pp);
        if derived != declared {
            return Err(AuthError::AddressMismatch { declared, derived });
        }
        Ok(declared)
    }

    /// Authenticate with FLEX_AUTH and return the sender. The checks run cheapest first: those of
    /// [`Self::check_flex_sender`], then the signature. Execution applies the same rules; whether
    /// the scheme is active in a revision is the caller's rule.
    pub fn authenticate_flex<V: FlexVerifier + ?Sized>(
        &self,
        auth: &FlexAuth,
        verifier: &V,
    ) -> Result<Address, AuthError> {
        let declared = self.check_flex_sender(auth)?;
        let digest = self.flex_signature_hash(auth.scheme_id, &auth.pp);
        if verifier.verify(auth.scheme_id, &auth.pp, &digest.0, &auth.auth_data) {
            Ok(declared)
        } else {
            Err(AuthError::InvalidSignature)
        }
    }

    /// The FLEX_AUTH signing payload: the canonical encoding with the signature emptied.
    /// `scheme_id` and `pp` stay signed.
    pub fn flex_signing_payload(&self, scheme_id: u8, pp: &[u8]) -> Vec<u8> {
        let auth = AuthField::FlexSigning { scheme_id, pp };
        let headers = self.headers(auth, false);
        let mut out = Vec::with_capacity(1 + headers.body.length_with_payload());
        out.put_u8(MONAD_TX_TYPE);
        headers.body.encode(&mut out);
        self.encode_fields(&headers, auth, &mut out);
        out
    }

    /// The digest a FLEX_AUTH signature signs: `keccak256` of [`Self::flex_signing_payload`].
    pub fn flex_signature_hash(&self, scheme_id: u8, pp: &[u8]) -> B256 {
        keccak256(self.flex_signing_payload(scheme_id, pp))
    }

    /// Attach FLEX_AUTH: a scheme, a key and its signature over [`Self::flex_signature_hash`].
    pub fn into_flex_signed(self, auth: FlexAuth) -> Signed<Self, MonadAuth> {
        Signed::new_unhashed(self, MonadAuth::Flex(auth))
    }

    /// The canonical EIP-2718 encoding with `auth`.
    pub fn encode_2718_with(&self, auth: &MonadAuth, out: &mut dyn BufMut) {
        let auth = AuthField::of(auth);
        let headers = self.headers(auth, false);
        out.put_u8(MONAD_TX_TYPE);
        headers.body.encode(out);
        self.encode_fields(&headers, auth, out);
    }

    /// The length of [`Self::encode_2718_with`].
    pub fn encode_2718_len_with(&self, auth: &MonadAuth) -> usize {
        1 + self
            .headers(AuthField::of(auth), false)
            .body
            .length_with_payload()
    }

    fn headers(&self, auth: AuthField<'_>, submission: bool) -> NativeHeaders {
        let entry_len = |n| entry_header(n).length_with_payload();
        let call = list_header(
            entry_len(self.to.length())
                + entry_len(self.value.length())
                + entry_len(self.input.length()),
        );
        let auth = list_header(auth.payload_length());
        let fees =
            list_header(self.max_priority_fee_per_gas.length() + self.max_fee_per_gas.length());
        let access_list_len = self.access_list.as_ref().map(Encodable::length);
        let features = list_header(
            entry_len(self.nonce.length())
                + entry_len(self.gas_limit.length())
                + entry_len(call.length_with_payload())
                + access_list_len.map_or(0, entry_len)
                + entry_len(auth.length_with_payload())
                + entry_len(fees.length_with_payload())
                + self.sender.map_or(0, |sender| entry_len(sender.length())),
        );
        let body = list_header(
            self.chain_id.length() + features.length_with_payload() + usize::from(submission),
        );
        NativeHeaders {
            access_list_len,
            call,
            auth,
            fees,
            features,
            body,
        }
    }

    fn encode_fields(&self, headers: &NativeHeaders, auth: AuthField<'_>, out: &mut dyn BufMut) {
        self.chain_id.encode(out);
        headers.features.encode(out);
        encode_entry(FEATURE_NONCE, &self.nonce, out);
        encode_entry(FEATURE_GAS_LIMIT, &self.gas_limit, out);
        begin_list_entry(FEATURE_CALL, &headers.call, out);
        encode_entry(CALL_DESTINATION, &self.to, out);
        encode_entry(CALL_VALUE, &self.value, out);
        encode_entry(CALL_DATA, &self.input, out);
        if let (Some(list), Some(len)) = (&self.access_list, headers.access_list_len) {
            entry_header(len).encode(out);
            out.put_u8(FEATURE_ACCESS_LIST);
            list.encode(out);
        }
        if auth.is_ecdsa() {
            begin_list_entry(FEATURE_SIGNATURE, &headers.auth, out);
            auth.encode_payload(out);
        }
        begin_list_entry(FEATURE_FEES, &headers.fees, out);
        self.max_priority_fee_per_gas.encode(out);
        self.max_fee_per_gas.encode(out);
        // FLEX_AUTH replaces the ECDSA signature and follows the fees.
        if !auth.is_ecdsa() {
            begin_list_entry(FEATURE_FLEX_AUTH, &headers.auth, out);
            auth.encode_payload(out);
        }
        // SENDER stays in the ECDSA signing form; only the signature is blanked.
        if let Some(sender) = &self.sender {
            encode_entry(FEATURE_SENDER, sender, out);
        }
    }

    /// Encode the RPC-only wrapper. The auxiliary data is always an empty list.
    pub fn encode_submission(&self, auth: &MonadAuth) -> Vec<u8> {
        let auth = AuthField::of(auth);
        let headers = self.headers(auth, true);
        let mut out = Vec::with_capacity(1 + headers.body.length_with_payload());
        out.put_u8(MONAD_TX_TYPE);
        headers.body.encode(&mut out);
        self.encode_fields(&headers, auth, &mut out);
        out.put_u8(alloy_rlp::EMPTY_LIST_CODE);
        out
    }

    /// Decode one bounded canonical body, or the RPC-only three-field body.
    /// Unknown features are not executable in this profile and fail closed.
    pub(crate) fn decode_body(
        buf: &mut &[u8],
        submission: bool,
    ) -> Result<Signed<Self, MonadAuth>, SubmissionDecodeError> {
        let encoded = *buf;
        let mut body = Header::decode_bytes(buf, true)?;
        let chain_id = u64::decode(&mut body)?;
        let mut features = Header::decode_bytes(&mut body, true)?;
        let mut auxiliary = if submission {
            Header::decode_bytes(&mut body, true)?
        } else {
            &[]
        };
        finish(body)?;

        let has_auxiliary = !auxiliary.is_empty();
        let mut previous_aux_key = 0;
        while !auxiliary.is_empty() {
            let (_, mut value) = entry(&mut auxiliary, &mut previous_aux_key)?;
            skip_feature_value(&mut value)?;
            finish(value)?;
        }

        let mut tx = Self {
            chain_id,
            ..Self::default()
        };
        let mut signature = None;
        let mut flex_auth = None;
        let mut previous = 0;
        let mut present = 0u32;
        let mut call_fields = 0;
        let mut unsupported = None;
        while !features.is_empty() {
            let (key, mut value) = entry(&mut features, &mut previous)?;
            match key {
                FEATURE_NONCE => tx.nonce = u64::decode(&mut value)?,
                FEATURE_GAS_LIMIT => tx.gas_limit = u64::decode(&mut value)?,
                FEATURE_CALL => {
                    let mut call = Header::decode_bytes(&mut value, true)?;
                    let mut call_previous = 0;
                    while !call.is_empty() {
                        let (key, mut field) = entry(&mut call, &mut call_previous)?;
                        match key {
                            CALL_DESTINATION => tx.to = TxKind::decode(&mut field)?,
                            CALL_VALUE => tx.value = U256::decode(&mut field)?,
                            CALL_DATA => tx.input = Bytes::decode(&mut field)?,
                            _ => return Err(Error::Custom("unknown call field").into()),
                        }
                        finish(field)?;
                        call_fields += 1;
                    }
                }
                FEATURE_ACCESS_LIST => tx.access_list = Some(AccessList::decode(&mut value)?),
                FEATURE_SIGNATURE => {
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
                FEATURE_FEES => {
                    let mut fees = Header::decode_bytes(&mut value, true)?;
                    tx.max_priority_fee_per_gas = u128::decode(&mut fees)?;
                    tx.max_fee_per_gas = u128::decode(&mut fees)?;
                    finish(fees)?;
                }
                FEATURE_FLEX_AUTH => {
                    let mut auth = Header::decode_bytes(&mut value, true)?;
                    let scheme_id = u8::decode(&mut auth)?;
                    let pp = Bytes::decode(&mut auth)?;
                    let auth_data = Bytes::decode(&mut auth)?;
                    finish(auth)?;
                    flex_auth = Some(FlexAuth {
                        scheme_id,
                        pp,
                        auth_data,
                    });
                }
                FEATURE_SENDER => tx.sender = Some(Address::decode(&mut value)?),
                _ => {
                    skip_feature_value(&mut value)?;
                    finish(value)?;
                    unsupported.get_or_insert(key);
                    continue;
                }
            }
            // Every key handled above is below 32, as is every required one. A key added later
            // need not be.
            present |= 1u32.checked_shl(key.into()).unwrap_or(0);
            finish(value)?;
        }
        if let Some(key) = unsupported {
            return Err(SubmissionDecodeError::UnsupportedFeature(key));
        }
        if has_auxiliary {
            return Err(Error::UnexpectedLength.into());
        }
        if present & REQUIRED_FEATURES != REQUIRED_FEATURES {
            return Err(Error::Custom("missing baseline feature").into());
        }
        if call_fields != 3 {
            return Err(Error::Custom("missing call field").into());
        }
        // Exactly one authentication; FLEX_AUTH also needs SENDER, since a key alone names no
        // account.
        let auth = match (signature, flex_auth) {
            (Some(_), Some(_)) => {
                return Err(Error::Custom("ECDSA signature and FLEX_AUTH are exclusive").into())
            }
            (None, None) => return Err(Error::Custom("missing sender authentication").into()),
            (Some(signature), None) => MonadAuth::Ecdsa(signature),
            (None, Some(_)) if tx.sender.is_none() => {
                return Err(Error::Custom("FLEX_AUTH requires SENDER").into())
            }
            (None, Some(flex_auth)) => MonadAuth::Flex(flex_auth),
        };
        if submission {
            Ok(Signed::new_unhashed(tx, auth))
        } else {
            // Hash only this canonical body. The caller may have more items in its buffer.
            let mut hasher = alloy_primitives::Keccak256::new();
            hasher.update([MONAD_TX_TYPE]);
            hasher.update(&encoded[..encoded.len() - buf.len()]);
            Ok(Signed::new_unchecked(tx, auth, hasher.finalize()))
        }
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
        let headers = self.headers(AuthField::EcdsaSigning, false);
        headers.body.encode(out);
        self.encode_fields(&headers, AuthField::EcdsaSigning, out);
    }
    fn payload_len_for_signature(&self) -> usize {
        1 + self
            .headers(AuthField::EcdsaSigning, false)
            .body
            .length_with_payload()
    }
}

impl RlpEcdsaEncodableTx for TxMonad {
    fn rlp_encoded_fields_length(&self) -> usize {
        self.headers(AuthField::EcdsaSigning, false)
            .body
            .payload_length
    }
    fn rlp_encode_fields(&self, out: &mut dyn BufMut) {
        let headers = self.headers(AuthField::EcdsaSigning, false);
        self.encode_fields(&headers, AuthField::EcdsaSigning, out);
    }
    fn rlp_header_signed(&self, signature: &Signature) -> Header {
        self.headers(AuthField::Ecdsa(signature), false).body
    }
    fn rlp_encode_signed(&self, signature: &Signature, out: &mut dyn BufMut) {
        let headers = self.headers(AuthField::Ecdsa(signature), false);
        headers.body.encode(out);
        self.encode_fields(&headers, AuthField::Ecdsa(signature), out);
    }
}

impl TxHashable<MonadAuth> for TxMonad {
    fn tx_hash_with_type(&self, auth: &MonadAuth, _ty: u8) -> TxHash {
        let mut out = Vec::with_capacity(self.encode_2718_len_with(auth));
        self.encode_2718_with(auth, &mut out);
        keccak256(out)
    }
}
