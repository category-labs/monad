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

//! Flexible authentication: the FLEX_AUTH feature (`0x0b`) of type 0x40 transactions.
//!
//! This module knows the schemes, their key and signature lengths, and how a key names an
//! account. Signature verification is C++, shared with execution; it reaches Rust through
//! `monad-flex-auth`, so this crate takes a [`FlexVerifier`] instead of linking it.

use alloy_primitives::{keccak256, Address, Bytes};

/// `scheme_id` of ML-DSA-65 (FIPS 204).
pub const ML_DSA_65: u8 = 0x01;

/// `scheme_id` of SLH-DSA-SHA2-128s (FIPS 205).
pub const SLH_DSA_SHA2_128S: u8 = 0x02;

/// The exact lengths of a scheme's public key (`pp`) and signature (`auth_data`), or `None` for
/// a scheme this crate does not know. Which known schemes are active is a per-revision rule that
/// callers apply.
pub const fn scheme_lengths(scheme_id: u8) -> Option<(usize, usize)> {
    match scheme_id {
        ML_DSA_65 => Some((1952, 3309)),
        SLH_DSA_SHA2_128S => Some((32, 7856)),
        _ => None,
    }
}

/// The address of the account that `pp` controls under `scheme_id`:
/// `keccak256(scheme_id ‖ pp)[12:]`.
pub fn address(scheme_id: u8, pp: &[u8]) -> Address {
    let mut preimage = Vec::with_capacity(1 + pp.len());
    preimage.push(scheme_id);
    preimage.extend_from_slice(pp);
    Address::from_word(keccak256(preimage))
}

/// The value of the FLEX_AUTH feature: a scheme, its public parameters (the public key) and its
/// authentication data (the signature).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct FlexAuth {
    pub scheme_id: u8,
    pub pp: Bytes,
    pub auth_data: Bytes,
}

/// Verifies FLEX_AUTH signatures: whether `auth_data` is a valid signature of `digest` by `pp`
/// under `scheme_id`, in the pure variant with an empty context. Consensus passes the shared
/// verifier from `monad-flex-auth`; any function with this signature also works, for tests.
pub trait FlexVerifier {
    fn verify(&self, scheme_id: u8, pp: &[u8], digest: &[u8; 32], auth_data: &[u8]) -> bool;
}

impl<F> FlexVerifier for F
where
    F: Fn(u8, &[u8], &[u8; 32], &[u8]) -> bool,
{
    fn verify(&self, scheme_id: u8, pp: &[u8], digest: &[u8; 32], auth_data: &[u8]) -> bool {
        self(scheme_id, pp, digest, auth_data)
    }
}
