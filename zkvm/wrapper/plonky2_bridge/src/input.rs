//! Registered FinalCompressed source and witness loading.
//!
//! Reuses the bounded extended-R1CS parser and Phase 1 registration from
//! `monad-zisk-relation`. The raw witness ABI and public mapping follow
//! `adapter/src/main.rs` and `adapter/src/profile.rs`; this module validates
//! the source equations before supplying canonical words to Plonky2.

use anyhow::{Context, Result, anyhow, bail, ensure};
use hypercat::{Field, Goldilocks};
use monad_zisk_relation::{
    gates::GateKind,
    profile::{FLAG_WIRE, Profile},
    r1cs::{MAX_R1CS_BYTES, R1cs, Term},
};
use std::{fs::File, io::Read, path::Path};

pub const RAW_WITNESS_WORDS: usize = 336_368;
pub const PUBLIC_WORDS: usize = 68;
pub const STATEMENT_BYTES: usize = 209;
const MAX_PROFILE_BYTES: usize = 16_384;
const MAX_GATE_SIGNALS: usize = 34;

pub struct Source {
    pub(crate) r1cs: R1cs,
    pub(crate) profile: Profile,
}

/// Canonical base-field values. No witness-dependent receipt is produced.
pub struct Witness {
    pub raw: Vec<u64>,
    pub publics: [u64; PUBLIC_WORDS],
}

pub fn load_source(r1cs_path: &Path, profile_path: &Path) -> Result<Source> {
    let profile_bytes = read_bounded(profile_path, MAX_PROFILE_BYTES)?;
    let profile = Profile::from_json(&profile_bytes).map_err(|e| anyhow!(e.to_string()))?;
    let encoded = read_bounded(r1cs_path, MAX_R1CS_BYTES)?;
    profile
        .check_r1cs_bytes(&encoded)
        .map_err(|e| anyhow!(e.to_string()))?;
    let r1cs = R1cs::parse(&encoded).context("parsing the registered extended R1CS")?;
    profile
        .check_source(&r1cs)
        .map_err(|e| anyhow!(e.to_string()))?;
    ensure!(
        r1cs.header.wire_count as usize == RAW_WITNESS_WORDS,
        "registered raw witness word count changed"
    );
    Ok(Source { r1cs, profile })
}

pub fn load_witness(source: &Source, raw_path: &Path, statement_path: &Path) -> Result<Witness> {
    let raw_bytes = read_bounded(raw_path, RAW_WITNESS_WORDS * 8)?;
    let raw = decode_raw(&raw_bytes, RAW_WITNESS_WORDS)?;
    drop(raw_bytes);
    let statement = read_bounded(statement_path, STATEMENT_BYTES)?;
    let publics = source
        .profile
        .expected_publics(&statement)
        .map_err(|e| anyhow!(e.to_string()))?
        .map(Goldilocks::as_canonical_u64);
    check_bindings(&raw, &publics)?;
    check_source_equations(&source.r1cs, &raw)?;
    Ok(Witness { raw, publics })
}

fn read_bounded(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let file = File::open(path).with_context(|| format!("opening {}", path.display()))?;
    let length = file.metadata()?.len();
    ensure!(length <= limit as u64, "input exceeds its size limit");
    let mut bytes = Vec::with_capacity(length as usize);
    file.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= limit, "input grew beyond its size limit");
    Ok(bytes)
}

fn decode_raw(bytes: &[u8], word_count: usize) -> Result<Vec<u64>> {
    let expected_bytes = word_count
        .checked_mul(8)
        .ok_or_else(|| anyhow!("raw witness size overflow"))?;
    ensure!(bytes.len() == expected_bytes, "raw witness length mismatch");
    let mut words = Vec::with_capacity(word_count);
    for (index, chunk) in bytes.chunks_exact(8).enumerate() {
        let word = u64::from_le_bytes(chunk.try_into().unwrap());
        ensure!(
            word < Goldilocks::MODULUS,
            "raw witness word {index} is not canonical Goldilocks"
        );
        words.push(word);
    }
    Ok(words)
}

fn check_bindings(raw: &[u64], publics: &[u64; PUBLIC_WORDS]) -> Result<()> {
    ensure!(raw.first() == Some(&1), "raw constant wire must equal one");
    ensure!(
        raw.get(FLAG_WIRE as usize) == Some(&1),
        "raw leaf-flag alias must equal one"
    );
    for (slot, public) in publics.iter().enumerate() {
        ensure!(
            raw.get(slot + 1) == Some(public),
            "raw public wire for slot {slot} differs from the registered statement"
        );
    }
    Ok(())
}

fn evaluate_combination(terms: &[Term], raw: &[u64]) -> Goldilocks {
    terms.iter().fold(Goldilocks::ZERO, |sum, term| {
        sum + term.coefficient * Goldilocks::from(raw[term.wire as usize])
    })
}

/// Independent source semantics, separate from the Plonky2 gadget compiler.
pub(crate) fn check_source_equations(source: &R1cs, raw: &[u64]) -> Result<()> {
    ensure!(
        raw.len() == source.header.wire_count as usize,
        "source and raw witness wire counts differ"
    );
    for (index, constraint) in source.constraints.iter().enumerate() {
        let a = evaluate_combination(source.combination(&constraint.a), raw);
        let b = evaluate_combination(source.combination(&constraint.b), raw);
        let c = evaluate_combination(source.combination(&constraint.c), raw);
        ensure!(a * b == c, "ordinary source constraint {index} failed");
    }
    let kinds = source
        .gate_definitions
        .iter()
        .map(|definition| GateKind::from_definition(&definition.name, &definition.parameters))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let mut signals = [0u64; MAX_GATE_SIGNALS];
    for (index, application) in source.gate_applications.iter().enumerate() {
        let kind = &kinds[application.definition as usize];
        let wires = source.application_wires(application);
        if wires.len() != kind.arity() || wires.len() > signals.len() {
            bail!("unsupported source gate signal count at application {index}");
        }
        for (signal, &wire) in signals[..wires.len()].iter_mut().zip(wires) {
            *signal = raw[wire as usize];
        }
        kind.check(&signals[..wires.len()])
            .with_context(|| format!("custom source application {index} failed"))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_encoding_is_exact_and_canonical() {
        let words = [0, 1, Goldilocks::MODULUS - 1];
        let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        assert_eq!(decode_raw(&bytes, words.len()).unwrap(), words);
        assert!(decode_raw(&bytes[..bytes.len() - 1], words.len()).is_err());
        assert!(decode_raw(&bytes, words.len() - 1).is_err());
        assert!(decode_raw(&Goldilocks::MODULUS.to_le_bytes(), 1).is_err());
        assert!(decode_raw(&u64::MAX.to_le_bytes(), 1).is_err());
    }

    #[test]
    fn all_registered_publics_and_leaf_alias_are_checked() {
        let profile =
            Profile::from_json(include_bytes!("../../results/phase1/profile.json")).unwrap();
        let mut statement = [0u8; STATEMENT_BYTES];
        for (index, byte) in statement.iter_mut().enumerate() {
            *byte = index as u8;
        }
        let publics = profile
            .expected_publics(&statement)
            .unwrap()
            .map(Goldilocks::as_canonical_u64);
        assert_eq!(publics[4], 0x0302_0100);
        assert_eq!(publics[56], 208);
        assert!(publics[57..].iter().all(|&word| word == 0));
        let mut raw = vec![0u64; FLAG_WIRE as usize + 1];
        raw[0] = 1;
        raw[FLAG_WIRE as usize] = 1;
        raw[1..=PUBLIC_WORDS].copy_from_slice(&publics);
        check_bindings(&raw, &publics).unwrap();
        for index in (0..=PUBLIC_WORDS).chain([FLAG_WIRE as usize]) {
            raw[index] ^= 1;
            assert!(check_bindings(&raw, &publics).is_err());
            raw[index] ^= 1;
        }
    }
}
