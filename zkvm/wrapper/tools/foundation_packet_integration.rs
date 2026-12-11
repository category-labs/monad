//! Interface tests use a reduced profile solely to exercise the native backend.
//! They do not retune the preserved 8192-row registration or prove zero knowledge.
#[path = "foundation_packet/packet.rs"]
mod packet;

use plonky2::field::types::Field;
use plonky2::fri::reduction_strategies::FriReductionStrategy;
use plonky2::iop::target::Target;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::terminal_zk::{Batching, FixedColumns, Parameters, Prover, F};

fn circuit() -> (Prover, Target, Target) {
    let mut cfg = CircuitConfig::standard_recursion_config();
    cfg.num_routed_wires = 37;
    cfg.security_bits = 1;
    cfg.fri_config.rate_bits = 3;
    cfg.fri_config.cap_height = 0;
    cfg.fri_config.num_query_rounds = 13;
    cfg.fri_config.proof_of_work_bits = 4;
    cfg.fri_config.reduction_strategy = FriReductionStrategy::Fixed(vec![4, 3]);
    let mut b = CircuitBuilder::<F, 2>::new(cfg);
    let x = b.add_virtual_target();
    let y = b.add_virtual_target();
    let product = b.mul(x, y);
    let sum = b.add(x, y);
    b.register_public_input(product);
    b.register_public_input(sum);
    let zero = b.zero();
    for _ in 2..68 {
        b.register_public_input(zero);
    }
    let prover = Prover::build(b, Parameters {
        batching: Batching::Affine, fixed_columns: FixedColumns::Derived,
        rate_bits: 3, queries: 13, work_bits: 4, folds: vec![4, 3],
    }).unwrap();
    (prover, x, y)
}

#[test]
fn native_packet_boundary_success_and_failure_paths() {
    let (prover, x, y) = circuit();
    let mut public = [F::ZERO; 68];
    public[0] = F::from_canonical_u64(42);
    public[1] = F::from_canonical_u64(13);
    let inputs = |a, b| {
        let mut w = PartialWitness::new();
        w.set_target(x, F::from_canonical_u64(a)).unwrap();
        w.set_target(y, F::from_canonical_u64(b)).unwrap();
        w
    };
    // Both witnesses exercise the actual native prover and compact encoder.
    // Their successful packets are verified by the existing byte verifier.
    for (a, b) in [(6, 7), (7, 6)] {
        let proof = packet::prove_once(&prover, inputs(a, b), &public).unwrap();
        assert!(packet::verify_packet(prover.verifier(), &proof, &public));
        assert!(!packet::verify_packet(prover.verifier(), &proof[..proof.len()-1], &public));
        let mut different_statement = public;
        different_statement[0] += F::ONE;
        assert!(!packet::verify_packet(prover.verifier(), &proof, &different_statement));
    }
    // Exercise a real backend error, the public arity guard and a mismatched
    // expected statement. Every normal failure has the same public value.
    assert_eq!(packet::prove_once(&prover, PartialWitness::new(), &public), None);
    assert_eq!(packet::prove_once(&prover, inputs(6, 7), &public[..67]), None);
    let mut different_statement = public;
    different_statement[0] += F::ONE;
    assert_eq!(packet::prove_once(&prover, inputs(6, 7), &different_statement), None);
    assert!(!packet::verify_packet(prover.verifier(), &[], &public));
}
