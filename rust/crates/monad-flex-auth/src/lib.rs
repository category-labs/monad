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

//! Rust binding for the flexible authentication signature verifier,
//! `monad_flex_auth_verify` in `category/crypto/flex_auth.h`. Execution and
//! consensus share that one implementation, so they accept exactly the same
//! signatures.
//!
//! The verifier links from `libmonad_execution`, which `monad-cxx` builds when
//! `TRIEDB_TARGET=triedb_driver`, as for every crate that links through
//! `monad-cxx`. A library that must also build without it, such as one a
//! `wasm32` target compiles, takes the verifier from its caller instead of
//! depending on this crate.

// Links libmonad_execution, which carries the verifier
use monad_cxx as _;

mod ffi {
    #![allow(dead_code, non_camel_case_types, non_upper_case_globals)]

    include!(concat!(env!("OUT_DIR"), "/bindings.rs"));
}

/// Length of the signing digest, in bytes.
pub const DIGEST_SIZE: usize = ffi::MONAD_FLEX_AUTH_DIGEST_SIZE as usize;

/// `scheme_id` of ML-DSA-65 (FIPS 204).
pub const ML_DSA_65: u8 = ffi::monad_flex_auth_scheme_MONAD_FLEX_AUTH_ML_DSA_65 as u8;

/// `scheme_id` of SLH-DSA-SHA2-128s (FIPS 205).
pub const SLH_DSA_SHA2_128S: u8 =
    ffi::monad_flex_auth_scheme_MONAD_FLEX_AUTH_SLH_DSA_SHA2_128S as u8;

/// Why verification failed. The verifier checks in this order and reports the
/// first failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// `scheme_id` names no supported scheme.
    UnknownScheme,
    /// The public parameters (`pp`), the public key, have the wrong length for
    /// the scheme.
    BadPpLength,
    /// The authentication data, the signature, has the wrong length for the
    /// scheme.
    BadAuthDataLength,
    /// The signature does not verify.
    InvalidSignature,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::UnknownScheme => "unknown flexible authentication scheme",
            Self::BadPpLength => "public key length does not match the scheme",
            Self::BadAuthDataLength => "signature length does not match the scheme",
            Self::InvalidSignature => "invalid signature",
        })
    }
}

impl std::error::Error for Error {}

/// The shared verifier, for `monad_transaction::TxEnvelope::authenticate_with`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Verifier;

impl monad_transaction::FlexVerifier for Verifier {
    fn verify(
        &self,
        scheme_id: u8,
        pp: &[u8],
        digest: &[u8; DIGEST_SIZE],
        auth_data: &[u8],
    ) -> bool {
        verify(scheme_id, pp, digest, auth_data).is_ok()
    }
}

/// Returns the lengths of the public key and the signature of `scheme_id`, or
/// `None` if it names no supported scheme.
pub fn lengths(scheme_id: u8) -> Option<(usize, usize)> {
    let mut pp_len = 0;
    let mut auth_data_len = 0;

    // SAFETY: both pointers are valid for writes.
    let supported =
        unsafe { ffi::monad_flex_auth_lengths(scheme_id, &mut pp_len, &mut auth_data_len) };

    supported.then_some((pp_len, auth_data_len))
}

/// Verifies `auth_data` as the signature of `scheme_id` by public key `pp`
/// over `digest`, a transaction's signing digest. Signatures are in the pure
/// variant with an empty context string.
pub fn verify(
    scheme_id: u8,
    pp: &[u8],
    digest: &[u8; DIGEST_SIZE],
    auth_data: &[u8],
) -> Result<(), Error> {
    // SAFETY: each pointer is valid for reads of the length passed with it,
    // and the verifier keeps none of them after it returns.
    let status = unsafe {
        ffi::monad_flex_auth_verify(
            scheme_id,
            pp.as_ptr(),
            pp.len(),
            digest.as_ptr(),
            auth_data.as_ptr(),
            auth_data.len(),
        )
    };

    match status {
        ffi::monad_flex_auth_status_MONAD_FLEX_AUTH_VALID => Ok(()),
        ffi::monad_flex_auth_status_MONAD_FLEX_AUTH_UNKNOWN_SCHEME => Err(Error::UnknownScheme),
        ffi::monad_flex_auth_status_MONAD_FLEX_AUTH_BAD_PP_LENGTH => Err(Error::BadPpLength),
        ffi::monad_flex_auth_status_MONAD_FLEX_AUTH_BAD_AUTH_DATA_LENGTH => {
            Err(Error::BadAuthDataLength)
        }
        // Any other status fails closed
        _ => Err(Error::InvalidSignature),
    }
}
