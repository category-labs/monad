//! Complete public submission framing; every byte is canonical and bounded.
use crate::Result;

const MAGIC: &[u8; 8] = b"MZKWP001";
pub const HEADER_BYTES: usize = 60;
pub const STATEMENT_BYTES: usize = 209;
pub const OVERHEAD_BYTES: usize = HEADER_BYTES + STATEMENT_BYTES;
pub const MAX_PROOF_BYTES: usize = 16 * 1024 * 1024;

pub struct Submission<'a> {
    pub statement: &'a [u8],
    pub proof: &'a [u8],
}

pub fn encode(package_id: &[u8; 32], statement: &[u8], proof: &[u8]) -> Result<Vec<u8>> {
    if statement.len() != STATEMENT_BYTES || proof.is_empty() || proof.len() > MAX_PROOF_BYTES {
        return Err("invalid submission dimensions".into());
    }
    let mut bytes = Vec::with_capacity(OVERHEAD_BYTES + proof.len());
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(package_id);
    bytes.extend_from_slice(&(proof.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&(STATEMENT_BYTES as u32).to_le_bytes());
    bytes.extend_from_slice(&[0; 8]);
    bytes.extend_from_slice(statement);
    bytes.extend_from_slice(proof);
    Ok(bytes)
}

pub fn decode<'a>(bytes: &'a [u8], trusted_package_id: &[u8; 32]) -> Result<Submission<'a>> {
    if bytes.len() < OVERHEAD_BYTES || bytes.len() > OVERHEAD_BYTES + MAX_PROOF_BYTES {
        return Err("submission length out of range".into());
    }
    if &bytes[..8] != MAGIC
        || &bytes[8..40] != trusted_package_id
        || u32::from_le_bytes(bytes[48..52].try_into()?) as usize != STATEMENT_BYTES
        || bytes[52..60] != [0; 8]
    {
        return Err("unregistered or noncanonical submission header".into());
    }
    let length = u64::from_le_bytes(bytes[40..48].try_into()?);
    if length == 0 || length as u128 != (bytes.len() - OVERHEAD_BYTES) as u128 {
        return Err("submission proof length mismatch".into());
    }
    Ok(Submission {
        statement: &bytes[HEADER_BYTES..OVERHEAD_BYTES],
        proof: &bytes[OVERHEAD_BYTES..],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn synthetic_maximum_wrapper_payload_has_exact_submission_framing() {
        // This tests framing only: placeholder bytes are not a cryptographic proof.
        let key = [7; 32];
        let statement = [13; STATEMENT_BYTES];
        let proof = vec![0; 118_491];
        let bytes = encode(&key, &statement, &proof).unwrap();
        assert_eq!(bytes.len(), 118_760);
        assert_eq!(bytes.len() - proof.len(), 269);
        let decoded = decode(&bytes, &key).unwrap();
        assert_eq!(decoded.statement, statement);
        assert_eq!(decoded.proof, proof);
    }
    #[test]
    fn exact_framing_rejects_every_header_and_length_variant() {
        let key = [7; 32];
        let statement = [13; STATEMENT_BYTES];
        let encoded = encode(&key, &statement, &[1, 2, 3]).unwrap();
        let decoded = decode(&encoded, &key).unwrap();
        assert_eq!(decoded.statement, statement);
        assert_eq!(decoded.proof, [1, 2, 3]);
        assert_eq!(encoded.len(), 272);
        for index in 0..HEADER_BYTES {
            let mut bad = encoded.clone();
            bad[index] ^= 1;
            assert!(decode(&bad, &key).is_err());
        }
        for length in 0..encoded.len() {
            assert!(decode(&encoded[..length], &key).is_err());
        }
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(decode(&trailing, &key).is_err());
        assert!(decode(&encoded, &[8; 32]).is_err());
        assert!(encode(&key, &statement[..208], &[1]).is_err());
    }
}
