//! Lossless statement-carrying envelope for a pinned compact Plonky2 proof.
//!
//! The stock serializer ends with 68 canonical little-endian field words. This
//! format omits that suffix and carries the 209-byte statement instead. The
//! caller derives the same words from the statement and an authenticated
//! program identity, reconstructs the stock encoding, and uses its existing
//! verifier. Decoding this envelope does not verify the proof or authenticate
//! a verifier digest supplied by an untrusted sender.

use anyhow::{Context, Result, ensure};
use plonky2::field::types::PrimeField64;
use sha2::{Digest, Sha256};

use crate::{F, input::PUBLIC_WORDS};

pub const MAGIC: [u8; 8] = *b"MZKP2001";
pub const HEADER_BYTES: usize = 60;
pub const STATEMENT_BYTES: usize = 209;
pub const PUBLIC_INPUT_BYTES: usize = PUBLIC_WORDS * 8;
pub const MAX_COMPACT_BYTES: usize = 64 * 1024 * 1024;
pub const MAX_BODY_BYTES: usize = MAX_COMPACT_BYTES - PUBLIC_INPUT_BYTES;
pub const MAX_SUBMISSION_BYTES: usize = HEADER_BYTES + STATEMENT_BYTES + MAX_BODY_BYTES;
const PACKAGE_DOMAIN: &[u8] = b"monad-zisk-plonky2-bridge/submission-package\0";

/// The kind is an externally selected protocol domain, not a field trusted
/// from the submitted bytes. Its numeric tags are part of this format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum StatementKind {
    Synthetic = 1,
    Registered = 2,
}

#[derive(Debug)]
pub struct DecodedSubmission<'a> {
    pub statement: &'a [u8],
    pub body: &'a [u8],
}

/// Domain, format version, statement kind, and the externally trusted digest
/// of the complete serialized verifier data identify the submission package.
pub fn package_id(verifier_digest: [u8; 32], kind: StatementKind) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(PACKAGE_DOMAIN);
    hash.update(MAGIC);
    hash.update([kind as u8]);
    hash.update(verifier_digest);
    hash.finalize().into()
}

/// Wrap an already serialized compact proof, checking its entire omitted
/// suffix against canonical encodings of the independently derived publics.
/// This framing function does not parse or verify the opaque proof body.
pub fn encode(
    verifier_digest: [u8; 32],
    kind: StatementKind,
    statement: &[u8],
    stock_compact: &[u8],
    expected: &[F; PUBLIC_WORDS],
) -> Result<Vec<u8>> {
    ensure!(
        statement.len() == STATEMENT_BYTES,
        "submission statement must be exactly 209 bytes"
    );
    ensure!(
        stock_compact.len() > PUBLIC_INPUT_BYTES && stock_compact.len() <= MAX_COMPACT_BYTES,
        "stock compact proof length is outside the submission limits"
    );
    check_statement_words(statement, expected)?;
    let body_length = stock_compact.len() - PUBLIC_INPUT_BYTES;
    let (body, public_bytes) = stock_compact.split_at(body_length);
    for (index, (encoded, expected)) in public_bytes.chunks_exact(8).zip(expected).enumerate() {
        ensure!(
            encoded == expected.to_canonical_u64().to_le_bytes(),
            "compact public input {index} differs from its canonical expected encoding"
        );
    }
    let length = HEADER_BYTES + STATEMENT_BYTES + body_length;
    let mut output = reserved_bytes(length)?;
    output.extend_from_slice(&MAGIC);
    output.extend_from_slice(&package_id(verifier_digest, kind));
    output.extend_from_slice(&(body_length as u64).to_le_bytes());
    output.extend_from_slice(&(STATEMENT_BYTES as u32).to_le_bytes());
    output.extend_from_slice(&[0; 8]);
    output.extend_from_slice(statement);
    output.extend_from_slice(body);
    Ok(output)
}

/// Parse without allocating or copying statement/proof bytes. The caller must
/// obtain `verifier_digest` and `kind` from its trusted verification policy.
/// Proof and statement authentication happen only during subsequent verification.
pub fn decode(
    bytes: &[u8],
    verifier_digest: [u8; 32],
    kind: StatementKind,
) -> Result<DecodedSubmission<'_>> {
    ensure!(
        bytes.len() >= HEADER_BYTES && bytes.len() <= MAX_SUBMISSION_BYTES,
        "submission length is outside the format limits"
    );
    ensure!(bytes[..8] == MAGIC, "unknown submission magic or version");
    ensure!(
        bytes[8..40] == package_id(verifier_digest, kind),
        "submission package does not match the trusted verifier and statement kind"
    );
    ensure!(bytes[52..60] == [0; 8], "nonzero submission reserved bytes");
    let body_length = u64::from_le_bytes(bytes[40..48].try_into().unwrap());
    let body_length = checked_body_length(body_length)?;
    let statement_length = u32::from_le_bytes(bytes[48..52].try_into().unwrap());
    ensure!(
        statement_length as usize == STATEMENT_BYTES,
        "submission statement length is not 209 bytes"
    );
    let body_offset = HEADER_BYTES + STATEMENT_BYTES;
    ensure!(
        bytes.len() == body_offset + body_length,
        "submission is truncated or contains trailing bytes"
    );
    Ok(DecodedSubmission {
        statement: &bytes[HEADER_BYTES..body_offset],
        body: &bytes[body_offset..],
    })
}

/// Reconstruct exactly the pinned stock encoding with canonical public words.
/// `expected` must be derived from the decoded statement and authenticated
/// program identity; this function cannot establish that caller obligation.
pub fn reconstruct(body: &[u8], expected: &[F; PUBLIC_WORDS]) -> Result<Vec<u8>> {
    checked_body_length(body.len() as u64)?;
    let mut output = reserved_bytes(body.len() + PUBLIC_INPUT_BYTES)?;
    output.extend_from_slice(body);
    for expected in expected {
        output.extend_from_slice(&expected.to_canonical_u64().to_le_bytes());
    }
    Ok(output)
}

fn checked_body_length(length: u64) -> Result<usize> {
    ensure!(
        length > 0 && length <= MAX_BODY_BYTES as u64,
        "submission proof body length is outside the format limits"
    );
    Ok(length as usize)
}

fn reserved_bytes(length: usize) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(length)
        .context("allocating bounded submission encoding")?;
    Ok(bytes)
}

fn check_statement_words(statement: &[u8], expected: &[F; PUBLIC_WORDS]) -> Result<()> {
    let mut padded = [0u8; 256];
    padded[..STATEMENT_BYTES].copy_from_slice(statement);
    for (index, (chunk, expected)) in padded.chunks_exact(4).zip(&expected[4..]).enumerate() {
        let value = u32::from_le_bytes(chunk.try_into().unwrap()) as u64;
        ensure!(
            expected.to_canonical_u64() == value,
            "expected public input {} differs from the submission statement",
            index + 4
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use plonky2::field::types::{Field, Field64};

    const DIGEST: [u8; 32] = [0x5a; 32];
    const KIND: StatementKind = StatementKind::Synthetic;

    fn fixture() -> ([u8; STATEMENT_BYTES], [F; PUBLIC_WORDS], Vec<u8>) {
        let statement = std::array::from_fn(|i| (i as u8).wrapping_mul(17));
        let expected = crate::synthetic::expected_publics(&statement).unwrap();
        // Deliberately opaque bytes: these are serialization fixtures, not proofs.
        let body: Vec<_> = (0..173).map(|i| (i as u8).wrapping_mul(13)).collect();
        let stock = reconstruct(&body, &expected).unwrap();
        (statement, expected, stock)
    }

    #[test]
    fn submission_round_trip_is_lossless_and_borrows_payloads() -> Result<()> {
        let (statement, expected, stock) = fixture();
        for kind in [StatementKind::Synthetic, StatementKind::Registered] {
            let encoded = encode(DIGEST, kind, &statement, &stock, &expected)?;
            ensure!(encoded.len() + 275 == stock.len());
            ensure!(encoded[..8] == MAGIC);
            ensure!(encoded[40..48] == 173u64.to_le_bytes());
            ensure!(encoded[48..52] == 209u32.to_le_bytes());
            let decoded = decode(&encoded, DIGEST, kind)?;
            ensure!(decoded.statement == statement);
            ensure!(decoded.statement.as_ptr() == encoded[HEADER_BYTES..].as_ptr());
            ensure!(decoded.body.as_ptr() == encoded[HEADER_BYTES + STATEMENT_BYTES..].as_ptr());
            ensure!(reconstruct(decoded.body, &expected)? == stock);
        }
        Ok(())
    }

    #[test]
    fn every_header_bit_mutation_and_wrong_domain_is_rejected() -> Result<()> {
        let (statement, expected, stock) = fixture();
        let encoded = encode(DIGEST, KIND, &statement, &stock, &expected)?;
        for index in 0..HEADER_BYTES {
            for bit in 0..8 {
                let mut altered = encoded.clone();
                altered[index] ^= 1 << bit;
                ensure!(
                    decode(&altered, DIGEST, KIND).is_err(),
                    "accepted header mutation at byte {index}, bit {bit}"
                );
            }
        }
        ensure!(decode(&encoded, [0x5b; 32], KIND).is_err());
        ensure!(decode(&encoded, DIGEST, StatementKind::Registered).is_err());
        ensure!(package_id(DIGEST, KIND) != package_id(DIGEST, StatementKind::Registered));
        Ok(())
    }

    #[test]
    fn truncated_trailing_empty_and_oversize_lengths_are_rejected() -> Result<()> {
        let (statement, expected, stock) = fixture();
        let encoded = encode(DIGEST, KIND, &statement, &stock, &expected)?;
        for length in 0..encoded.len() {
            ensure!(decode(&encoded[..length], DIGEST, KIND).is_err());
        }
        let mut trailing = encoded.clone();
        trailing.push(0);
        ensure!(decode(&trailing, DIGEST, KIND).is_err());
        for body_length in [0, MAX_BODY_BYTES as u64 + 1, u64::MAX] {
            let mut altered = encoded.clone();
            altered[40..48].copy_from_slice(&body_length.to_le_bytes());
            ensure!(decode(&altered, DIGEST, KIND).is_err());
        }
        for statement_length in [0u32, 208, 210, u32::MAX] {
            let mut altered = encoded.clone();
            altered[48..52].copy_from_slice(&statement_length.to_le_bytes());
            ensure!(decode(&altered, DIGEST, KIND).is_err());
        }
        ensure!(checked_body_length(MAX_BODY_BYTES as u64)? == MAX_BODY_BYTES);
        ensure!(checked_body_length(MAX_BODY_BYTES as u64 + 1).is_err());
        ensure!(reconstruct(&[], &expected).is_err());
        ensure!(encode(DIGEST, KIND, &statement[..208], &stock, &expected).is_err());
        ensure!(encode(DIGEST, KIND, &[0; 210], &stock, &expected).is_err());
        ensure!(encode(DIGEST, KIND, &statement, &[], &expected).is_err());
        ensure!(encode(DIGEST, KIND, &statement, &stock[173..], &expected).is_err());
        Ok(())
    }

    #[test]
    fn every_omitted_public_word_must_match_canonical_expected_bytes() -> Result<()> {
        let (statement, expected, stock) = fixture();
        for index in 0..PUBLIC_WORDS {
            let mut altered = stock.clone();
            altered[173 + 8 * index] ^= 1;
            ensure!(encode(DIGEST, KIND, &statement, &altered, &expected).is_err());
            let mut wrong_expected = expected;
            wrong_expected[index] += F::ONE;
            ensure!(encode(DIGEST, KIND, &statement, &stock, &wrong_expected).is_err());
        }
        // The final padded public word is zero. Its congruent noncanonical
        // integer encoding must not be silently accepted as the same field value.
        let mut noncanonical = stock.clone();
        let offset = noncanonical.len() - 8;
        noncanonical[offset..].copy_from_slice(&F::ORDER.to_le_bytes());
        ensure!(encode(DIGEST, KIND, &statement, &noncanonical, &expected).is_err());
        Ok(())
    }

    #[test]
    fn framing_does_not_claim_to_authenticate_statement_or_body() -> Result<()> {
        let (statement, expected, stock) = fixture();
        let encoded = encode(DIGEST, KIND, &statement, &stock, &expected)?;
        let mut changed_statement = encoded.clone();
        changed_statement[HEADER_BYTES] ^= 1;
        let decoded = decode(&changed_statement, DIGEST, KIND)?;
        let changed_expected = crate::synthetic::expected_publics(decoded.statement)?;
        ensure!(reconstruct(decoded.body, &changed_expected)? != stock);
        ensure!(encode(DIGEST, KIND, decoded.statement, &stock, &expected).is_err());
        let mut changed_body = encoded;
        changed_body[HEADER_BYTES + STATEMENT_BYTES] ^= 1;
        let decoded = decode(&changed_body, DIGEST, KIND)?;
        ensure!(reconstruct(decoded.body, &expected)? != stock);
        Ok(())
    }
}
