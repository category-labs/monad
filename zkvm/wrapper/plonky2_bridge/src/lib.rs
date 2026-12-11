//! Native Goldilocks bridge for the registered ZisK FinalCompressed relation.
//! The proof extension is quadratic; source cubic arithmetic uses three base wires.

pub type F = plonky2::field::goldilocks_field::GoldilocksField;
pub const D: usize = 2;

pub use monad_zisk_relation::poseidon2_constants;
pub mod accounting;
pub mod compiler;
pub mod gadgets;
pub mod input;
pub mod preflight;
pub mod profiles;
pub mod recursion;
pub mod submission;
pub mod synthetic;
