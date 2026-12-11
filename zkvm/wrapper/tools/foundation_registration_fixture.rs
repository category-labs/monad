//! Diagnostic registration only. Compiled inside a private copy of the pinned backend.
//! This fixture does not generate a witness or a proof.
use super::*;
use crate::fri::reduction_strategies::FriReductionStrategy;
use crate::gates::noop::NoopGate;
use crate::iop::target::Target;
use crate::plonk::circuit_data::CircuitConfig;
use serde_json::json;
use std::path::Path;

fn circuit(rate: usize, pad: usize) -> (CircuitBuilder<F, 2>, [Target; 2], Parameters) {
    let mut config = CircuitConfig::standard_recursion_config();
    config.num_routed_wires = 37;
    // The small index-equivalence test is not a security instantiation.
    config.security_bits = if rate == 3 { 1 } else { 100 };
    config.fri_config.rate_bits = rate;
    config.fri_config.cap_height = 0;
    config.fri_config.num_query_rounds = 13;
    config.fri_config.proof_of_work_bits = 32;
    config.fri_config.reduction_strategy = FriReductionStrategy::Fixed(vec![4, 3]);
    let mut builder = CircuitBuilder::<F, 2>::new(config);
    let x = builder.add_virtual_target();
    let y = builder.add_virtual_target();
    let product = builder.mul(x, y);
    let sum = builder.add(x, y);
    builder.register_public_input(product);
    builder.register_public_input(sum);
    let zero = builder.zero();
    for _ in 2..68 {
        builder.register_public_input(zero);
    }
    while builder.num_gates() < pad {
        builder.add_gate(NoopGate, vec![]);
    }
    let parameters = Parameters {
        batching: Batching::Affine,
        fixed_columns: FixedColumns::Derived,
        rate_bits: rate,
        queries: 13,
        work_bits: 32,
        folds: vec![4, 3],
    };
    (builder, [x, y], parameters)
}

fn diagnostic_build(builder: CircuitBuilder<F, 2>, params: Parameters) -> Prover {
    let mut builder = builder;
    builder.enable_terminal_zk_mask_rows();
    Prover::from_masked_data(builder.build_with_options::<C>(false), params).unwrap()
}

fn fields_bytes(values: impl IntoIterator<Item = F>) -> Vec<u8> {
    values.into_iter().flat_map(|x| x.to_canonical_u64().to_le_bytes()).collect()
}

fn save(prover: &Prover, inputs: [Target; 2], output: &Path) {
    let v = prover.verifier();
    let common = v.common();
    let n = common.degree();
    let common_bytes = common.to_bytes(&DefaultGateSerializer).unwrap();
    assert_eq!(&CommonCircuitData::<F, 2>::from_bytes(common_bytes.clone(), &DefaultGateSerializer).unwrap(), common);
    std::fs::write(output.join("common.bin"), &common_bytes).unwrap();
    std::fs::write(output.join("fixed-coefficients.bin"), fields_bytes(
        prover.constants.iter().flat_map(|p| p.coeffs.iter().copied()))).unwrap();
    std::fs::write(output.join("representatives.bin"),
        prover.data.prover_only.representative_map.iter()
            .flat_map(|&r| u32::try_from(r).unwrap().to_le_bytes()).collect::<Vec<_>>()).unwrap();
    let mut params_bytes = Vec::new();
    v.parameters.encode(&mut params_bytes);
    std::fs::write(output.join("parameters.bin"), &params_bytes).unwrap();
    let mut index = b"monad-terminal-zk-v1".to_vec();
    index.extend_from_slice(&params_bytes);
    index.extend_from_slice(&common_bytes);
    assert_eq!(hash::hash256(0x1000, &index), v.constants_namespace);
    index.extend_from_slice(&(prover.constants.len() as u64).to_le_bytes());
    index.extend_from_slice(&(n as u64).to_le_bytes());
    index.extend_from_slice(&fields_bytes(prover.constants.iter().flat_map(|p| p.coeffs.iter().copied())));
    assert_eq!(&hash::hash256(0x1001, &index), v.registration_digest());
    std::fs::write(output.join("registration-preimage.bin"), &index).unwrap();
    let mut generators = std::collections::BTreeMap::new();
    for generator in &prover.data.prover_only.generators {
        *generators.entry(generator.0.id()).or_insert(0usize) += 1;
    }
    let meta = json!({
        "scope": "Worked multiplication/sum relation, not the ZisK verifier",
        "relation": "s[0]=x*y; s[1]=x+y; s[2..68]=0 over Goldilocks",
        "rows": n, "wires": common.config.num_wires,
        "routed_wires": common.config.num_routed_wires,
        "constants": common.num_constants, "num_gate_constraints": common.num_gate_constraints,
        "public_input_count": common.num_public_inputs,
        "private_target_indices": inputs.map(|t| t.index(135, n)),
        "public_target_indices": prover.data.prover_only.public_inputs.iter()
            .map(|t| t.index(135, n)).collect::<Vec<_>>(),
        "gates": common.gates.iter().map(|g| json!({
            "id": g.0.id(), "degree": g.0.degree(), "constraints": g.0.num_constraints()
        })).collect::<Vec<_>>(),
        "selectors": common.selectors_info,
        "coset_shifts": common.k_is.iter().map(|x| x.to_canonical_u64()).collect::<Vec<_>>(),
        "subgroup_generator": prover.data.prover_only.subgroup[1].to_canonical_u64(),
        "generator_counts": generators,
        "parameters": {"rate_bits": 11, "queries": 13, "work_bits": 32, "folds": [4, 3],
            "batching": "affine", "fixed_columns": "derived"},
        "degree_schedule": v.parameters().degree_schedule(n).unwrap(),
        "registration_digest": v.registration_digest().iter().map(|b| format!("{b:02x}")).collect::<String>(),
        "common_bytes": common_bytes.len(),
        "fixed_coefficient_bytes": v.fixed_coefficient_bytes(),
        "proof_generated": false,
        "discarded_index_tree_omitted": true,
    });
    std::fs::write(output.join("registration.json"), serde_json::to_vec_pretty(&meta).unwrap()).unwrap();
}

#[test]
fn foundation_registration_export() {
    let out = std::env::var_os("FOUNDATION_REGISTRATION_OUTPUT").expect("output path required");
    let output = Path::new(&out);
    assert!(!output.exists(), "use a fresh output directory");
    std::fs::create_dir_all(output).unwrap();
    // Supplement the dependency proof with an exact comparison on a manageable
    // ordinary build. This is not evidence for the frozen rate's soundness bound.
    let (b, _, p) = circuit(3, 0);
    let reference = Prover::build(b, p).unwrap();
    let (b, _, p) = circuit(3, 0);
    let diagnostic = diagnostic_build(b, p);
    assert_eq!(reference.verifier.common, diagnostic.verifier.common);
    assert_eq!(reference.constants, diagnostic.constants);
    assert_eq!(reference.verifier.registration_digest, diagnostic.verifier.registration_digest);
    std::fs::write(output.join("discarded-tree-comparison.json"), serde_json::to_vec_pretty(&json!({
        "rows": reference.verifier.common.degree(), "rate_bits": 3,
        "common_equal": true, "fixed_coefficients_equal": true, "registration_digest_equal": true
    })).unwrap()).unwrap();
    drop(reference);
    drop(diagnostic);
    std::env::set_var("FOUNDATION_BUILDER_DUMP", output);
    let (b, inputs, p) = circuit(11, 4096);
    let prover = diagnostic_build(b, p);
    std::env::remove_var("FOUNDATION_BUILDER_DUMP");
    assert_eq!(prover.verifier.common.degree(), 8192);
    assert_eq!(prover.verifier.parameters.degree_schedule(8192).unwrap(), vec![8256, 520, 68]);
    save(&prover, inputs, output);
}
