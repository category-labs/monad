//! Atomic public interface for the standalone foundation prover.
//!
//! `None` is the only normal failure result. The caller publishes the returned
//! packet only after this function returns. It must not expose private logs,
//! intermediate prover state, process timing, or automatic retry information.
//! The F6 theorem additionally requires a trusted admissible registration,
//! satisfying inputs, and assignments restricted to original private targets.
//! This module does not establish those premises for arbitrary callers.

use plonky2::iop::witness::PartialWitness;
use plonky2::terminal_zk::{F, Prover, Verifier};

/// Make one attempt, returning a complete packet or the single public failure.
///
/// `expected_public_inputs` comes from the caller's authenticated statement.
/// Normal backend errors are discarded without formatting or logging them.
/// Process faults, allocation failure and panics are outside the F6 model.
pub fn prove_once(
    prover: &Prover,
    inputs: PartialWitness<F>,
    expected_public_inputs: &[F],
) -> Option<Vec<u8>> {
    if expected_public_inputs.len() != prover.verifier().common().num_public_inputs {
        return None;
    }
    let proof = prover.prove(inputs).ok()?;
    if proof.public_inputs != expected_public_inputs {
        return None;
    }
    proof.to_bytes(prover.verifier()).ok()
}

/// Verify a complete packet using the authenticated registration and statement.
/// Parsing alone is not acceptance. Detailed verifier errors stay private.
pub fn verify_packet(verifier: &Verifier, packet: &[u8], expected_public_inputs: &[F]) -> bool {
    verifier.verify_bytes(packet, expected_public_inputs).is_ok()
}
