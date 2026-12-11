//! Public registration for the captured Phase 1 verifier and guest.
use crate::{Result, r1cs::R1cs};
use hypercat::{Field, Goldilocks as F};
use serde::Deserialize;
use sha2::{Digest, Sha256};

pub const R1CS_SHA256: &str = "3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b";
pub const FLAG_WIRE: u32 = 85;
const SETUP: [u64; 4] = [
    3795851652538957237,
    5482180048222491576,
    7011666722213697539,
    10203834865783479730,
];
const PROGRAM: [u64; 4] = [
    7911411177648668813,
    16761123016192122323,
    13820942459597082426,
    11277076215552319719,
];

#[derive(Deserialize)]
pub struct Profile {
    r1cs_sha256: String,
    expected_setup_key_decimal: [String; 4],
    expected_program_key_decimal: [String; 4],
    leaf_flag_raw_wire: u32,
    hash_family: String,
    proof_kind: String,
    leaf_flag: u64,
    public_words: usize,
    application_bytes: usize,
    application_output_slots: usize,
}

impl Profile {
    pub fn from_json(bytes: &[u8]) -> Result<Self> {
        let profile: Self = serde_json::from_slice(bytes)?;
        if profile.r1cs_sha256 != R1CS_SHA256
            || profile.leaf_flag_raw_wire != FLAG_WIRE
            || profile.hash_family != "Poseidon2"
            || profile.proof_kind != "VadcopFinal"
            || profile.leaf_flag != 1
            || profile.public_words != 69
            || profile.application_bytes != 209
            || profile.application_output_slots != 64
        {
            return Err("unregistered circuit or application profile".into());
        }
        for i in 0..4 {
            if profile.expected_setup_key_decimal[i] != SETUP[i].to_string()
                || profile.expected_program_key_decimal[i] != PROGRAM[i].to_string()
            {
                return Err("unregistered setup or program key".into());
            }
        }
        Ok(profile)
    }

    pub fn check_r1cs_bytes(&self, bytes: &[u8]) -> Result<()> {
        if format!("{:x}", Sha256::digest(bytes)) != self.r1cs_sha256 {
            return Err("R1CS differs from registered setup-bound circuit".into());
        }
        Ok(())
    }

    pub fn check_source(&self, source: &R1cs) -> Result<()> {
        if source.header.wire_count != 336368
            || source.header.public_output_count != 68
            || source.header.public_input_count != 0
            || source.header.private_input_count != 46240
            || source.wire_to_label.get(FLAG_WIRE as usize) != Some(&149629)
        {
            return Err("registered circuit interface mismatch".into());
        }
        Ok(())
    }

    /// The verifier constructs this column from registered identity and all statement bytes.
    pub fn expected_publics(&self, statement: &[u8]) -> Result<[F; 68]> {
        if statement.len() != 209 {
            return Err("statement must be exactly 209 bytes".into());
        }
        let mut padded = [0u8; 256];
        padded[..209].copy_from_slice(statement);
        let mut values = [F::ZERO; 68];
        for i in 0..4 {
            values[i] = F::from(PROGRAM[i]);
        }
        for (i, bytes) in padded.chunks_exact(4).enumerate() {
            values[4 + i] = F::from(u32::from_le_bytes(bytes.try_into()?) as u64);
        }
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const PROFILE: &[u8] = include_bytes!("../../results/phase1/profile.json");
    #[test]
    fn complete_encoding_and_registration() {
        let profile = Profile::from_json(PROFILE).unwrap();
        let statement: Vec<_> = (0..209).map(|i| i as u8).collect();
        let values = profile.expected_publics(&statement).unwrap();
        assert_eq!(values[4], F::from(0x03020100));
        assert_eq!(values[56], F::from(208));
        assert!(values[57..].iter().all(|&v| v == F::ZERO));
        assert!(profile.expected_publics(&statement[..208]).is_err());
        for field in ["expected_setup_key_decimal", "expected_program_key_decimal"] {
            let mut bad: serde_json::Value = serde_json::from_slice(PROFILE).unwrap();
            bad[field][0] = serde_json::Value::String("0".to_owned());
            assert!(Profile::from_json(&serde_json::to_vec(&bad).unwrap()).is_err());
        }
        assert!(profile.check_r1cs_bytes(&[0]).is_err());
    }
}
