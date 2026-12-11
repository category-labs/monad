//! Pinned ZisK extended-R1CS to three-column Hypercat relation adapter.
pub mod gates;
pub mod hypercat_bridge;
pub mod ir;
pub mod lower;
pub mod poseidon2_constants;
pub mod profile;
pub mod prover_parameters;
pub mod public_selectors;
pub mod r1cs;
pub mod submission;

pub type Error = Box<dyn std::error::Error>;
pub type Result<T> = std::result::Result<T, Error>;

#[cfg(test)]
mod lower_tests;
