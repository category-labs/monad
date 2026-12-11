//! Native Goldilocks constraints for the pinned ProofMan FinalCompressed gates.
//!
//! Wire order and parameters follow `adapter/GATES.md`. The three-coordinate
//! extension in CMul/EvPol4 is represented in base-field wires with u^3 = u + 1;
//! it is distinct from Plonky2's quadratic proof extension.

use anyhow::{Result, bail, ensure};
use plonky2::field::goldilocks_field::GoldilocksField as F;
use plonky2::field::types::Field;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::plonk::circuit_builder::CircuitBuilder;

use crate::poseidon2_constants::{DIAGONAL, ROUND_CONSTANTS};

const MODULUS: u64 = 0xffff_ffff_0000_0001;
type Builder = CircuitBuilder<F, 2>;
type Cubic = [Target; 3];

#[derive(Clone, Copy)]
enum Kind {
    Cmul,
    Poseidon,
    ConditionalPoseidon,
    EvPol4,
    Fft4 {
        first: F,
        increment: F,
        scale: F,
        radix: u64,
    },
    TreeSelector,
    ValueSelector,
}

impl Kind {
    fn parse(name: &str, parameters: &[u64]) -> Result<Self> {
        if name == "FFT4" {
            let &[first, increment, scale, radix] = parameters else {
                bail!("FFT4 requires [firstW, incW, scale, type]");
            };
            ensure!(matches!(radix, 2 | 4), "unsupported FFT4 type {radix}");
            ensure!(
                first < MODULUS && increment < MODULUS && scale < MODULUS,
                "FFT4 parameters must be canonical Goldilocks elements"
            );
            return Ok(Self::Fft4 {
                first: F::from_canonical_u64(first),
                increment: F::from_canonical_u64(increment),
                scale: F::from_canonical_u64(scale),
                radix,
            });
        }
        let kind = match name {
            "CMul" => Self::Cmul,
            "Poseidon2_16" => Self::Poseidon,
            "CustPoseidon2_16" => Self::ConditionalPoseidon,
            "EvPol4" => Self::EvPol4,
            "TreeSelector4" => Self::TreeSelector,
            "SelectValueArity4" => Self::ValueSelector,
            _ => bail!("unsupported custom gate {name}"),
        };
        ensure!(parameters.is_empty(), "{name} does not accept parameters");
        Ok(kind)
    }

    const fn arity(self) -> usize {
        match self {
            Self::Cmul => 9,
            Self::Poseidon => 32,
            Self::ConditionalPoseidon => 34,
            Self::EvPol4 => 27,
            Self::Fft4 { .. } => 24,
            Self::TreeSelector => 17,
            Self::ValueSelector => 22,
        }
    }
}

/// Constrain one serialized custom-gate application using packed native arithmetic.
/// Reject malformed definitions before changing the circuit. Signal canonicality is
/// checked by the witness reader; Targets themselves represent field elements.
pub fn constrain_gate(
    builder: &mut CircuitBuilder<F, 2>,
    name: &str,
    parameters: &[u64],
    wires: &[Target],
) -> Result<()> {
    let kind = Kind::parse(name, parameters)?;
    ensure!(
        wires.len() == kind.arity(),
        "{name} requires {} wires, got {}",
        kind.arity(),
        wires.len()
    );
    let b = builder;
    let w = wires;
    match kind {
        Kind::Cmul => {
            let result = cmul(b, triple(w, 0), triple(w, 3));
            connect_slice(b, &result, &w[6..9]);
        }
        Kind::Poseidon => {
            let result = poseidon2(b, w[..16].try_into().unwrap());
            connect_slice(b, &result, &w[16..32]);
        }
        Kind::ConditionalPoseidon => {
            let key = [w[16], w[17]];
            assert_keys(b, key);
            // Insert group zero at the key's slot; retain groups 1,2,3 in order.
            const ORDER: [[usize; 4]; 4] = [[0, 1, 2, 3], [1, 0, 2, 3], [1, 2, 0, 3], [1, 2, 3, 0]];
            let mut state = [w[0]; 16];
            for block in 0..4 {
                for lane in 0..4 {
                    let choices = core::array::from_fn(|k| w[4 * ORDER[k][block] + lane]);
                    state[4 * block + lane] = select4(b, key, choices);
                }
            }
            let result = poseidon2(b, state);
            connect_slice(b, &result, &w[18..34]);
        }
        Kind::EvPol4 => {
            let x = triple(w, 15);
            let square = cmul(b, x, x);
            let c3x = cmul(b, triple(w, 9), x);
            let high_linear = add3(b, c3x, triple(w, 6));
            let c4square = cmul(b, triple(w, 12), square);
            let accumulator = add3(b, c4square, high_linear);
            let c1x = cmul(b, triple(w, 3), x);
            let low = add3(b, c1x, triple(w, 0));
            let high = cmul(b, accumulator, square);
            let result = add3(b, high, low);
            connect_slice(b, &result, &w[18..21]);
            connect_slice(b, &square, &w[21..24]);
            connect_slice(b, &accumulator, &w[24..27]);
        }
        Kind::Fft4 {
            first,
            increment,
            scale,
            radix,
        } => {
            let square = first * first;
            for lane in 0..3 {
                let [x0, x1, x2, x3] = [w[lane], w[3 + lane], w[6 + lane], w[9 + lane]];
                let result = if radix == 4 {
                    // Distribute scale into the four fixed input coefficients.
                    let a = b.mul_const(scale, x0);
                    let bb = b.mul_const(scale * square, x1);
                    let c = b.mul_const(scale * first, x2);
                    let d = b.mul_const(scale * first * square, x3);
                    let even = b.add(a, bb);
                    let odd = b.sub(a, bb);
                    let plus = b.add(c, d);
                    let difference = b.sub(c, d);
                    let minus = b.mul_const(increment, difference);
                    [
                        b.add(even, plus),
                        b.add(odd, minus),
                        b.sub(even, plus),
                        b.sub(odd, minus),
                    ]
                } else {
                    let a = b.mul_const(scale, x0);
                    let bb = b.mul_const(scale * first, x1);
                    let c = b.mul_const(scale, x2);
                    let d = b.mul_const(scale * first * increment, x3);
                    [b.add(a, bb), b.sub(a, bb), b.add(c, d), b.sub(c, d)]
                };
                for j in 0..4 {
                    b.connect(result[j], w[12 + 3 * j + lane]);
                }
            }
        }
        Kind::TreeSelector => constrain_selector::<3>(b, w),
        Kind::ValueSelector => constrain_selector::<4>(b, w),
    }
    Ok(())
}

#[inline]
fn triple(w: &[Target], start: usize) -> Cubic {
    [w[start], w[start + 1], w[start + 2]]
}

fn connect_slice(b: &mut Builder, computed: &[Target], claimed: &[Target]) {
    debug_assert_eq!(computed.len(), claimed.len());
    for (&a, &c) in computed.iter().zip(claimed) {
        b.connect(a, c);
    }
}

#[inline]
fn add3(b: &mut Builder, a: Cubic, c: Cubic) -> Cubic {
    [b.add(a[0], c[0]), b.add(a[1], c[1]), b.add(a[2], c[2])]
}

fn cmul(b: &mut Builder, x: Cubic, y: Cubic) -> Cubic {
    // Six-product schedule from the adapter; reduce modulo u^3-u-1.
    let x01 = b.add(x[0], x[1]);
    let y01 = b.add(y[0], y[1]);
    let x02 = b.add(x[0], x[2]);
    let y02 = b.add(y[0], y[2]);
    let x12 = b.add(x[1], x[2]);
    let y12 = b.add(y[1], y[2]);
    let a = b.mul(x01, y01);
    let c = b.mul(x02, y02);
    let d = b.mul(x12, y12);
    let e = b.mul(x[0], y[0]);
    let f = b.mul(x[1], y[1]);
    let g = b.mul(x[2], y[2]);
    let h = b.sub(e, f);
    let dh = b.add(d, h);
    let out0 = b.sub(dh, g);
    let ad = b.add(a, d);
    let ad_minus_2f = b.mul_const_add(-F::TWO, f, ad);
    let out1 = b.sub(ad_minus_2f, e);
    let out2 = b.sub(c, h);
    [out0, out1, out2]
}

#[inline]
fn assert_keys(b: &mut Builder, key: [Target; 2]) {
    b.assert_bool(BoolTarget::new_unsafe(key[0]));
    b.assert_bool(BoolTarget::new_unsafe(key[1]));
}

#[inline]
fn select2(b: &mut Builder, bit: Target, low: Target, high: Target) -> Target {
    if low == high {
        return low;
    }
    let difference = b.sub(high, low);
    b.mul_add(bit, difference, low)
}

#[inline]
fn select4(b: &mut Builder, key: [Target; 2], choices: [Target; 4]) -> Target {
    let low = select2(b, key[0], choices[0], choices[1]);
    let high = select2(b, key[0], choices[2], choices[3]);
    select2(b, key[1], low, high)
}

fn constrain_selector<const WIDTH: usize>(b: &mut Builder, w: &[Target]) {
    let key = [w[4 * WIDTH], w[4 * WIDTH + 1]];
    assert_keys(b, key);
    for lane in 0..WIDTH {
        let result = select4(
            b,
            key,
            [
                w[lane],
                w[WIDTH + lane],
                w[2 * WIDTH + lane],
                w[3 * WIDTH + lane],
            ],
        );
        b.connect(result, w[4 * WIDTH + 2 + lane]);
    }
}

#[inline]
fn power7(b: &mut Builder, value: Target, constant: u64) -> Target {
    let x = b.add_const(value, F::from_canonical_u64(constant));
    let x2 = b.mul(x, x);
    let x3 = b.mul(x2, x);
    let x6 = b.mul(x3, x3);
    b.mul(x6, x)
}

#[inline]
fn m4(b: &mut Builder, x: [Target; 4]) -> [Target; 4] {
    let t0 = b.add(x[0], x[1]);
    let t1 = b.add(x[2], x[3]);
    let t2 = b.mul_const_add(F::TWO, x[1], t1);
    let t3 = b.mul_const_add(F::TWO, x[3], t0);
    let t4 = b.mul_const_add(F::from_canonical_u64(4), t1, t3);
    let t5 = b.mul_const_add(F::from_canonical_u64(4), t0, t2);
    let t6 = b.add(t3, t5);
    let t7 = b.add(t2, t4);
    [t6, t5, t7, t4]
}

fn external_layer(b: &mut Builder, state: [Target; 16]) -> [Target; 16] {
    let mut mat = state;
    for block in 0..4 {
        let start = 4 * block;
        let result = m4(
            b,
            [
                state[start],
                state[start + 1],
                state[start + 2],
                state[start + 3],
            ],
        );
        mat[start..start + 4].copy_from_slice(&result);
    }
    let mut sums = [state[0]; 4];
    for lane in 0..4 {
        let lo = b.add(mat[lane], mat[4 + lane]);
        let hi = b.add(mat[8 + lane], mat[12 + lane]);
        sums[lane] = b.add(lo, hi);
    }
    core::array::from_fn(|i| b.add(mat[i], sums[i % 4]))
}

fn poseidon2(b: &mut Builder, input: [Target; 16]) -> [Target; 16] {
    let mut state = external_layer(b, input);
    for round in 0..4 {
        for lane in 0..16 {
            state[lane] = power7(b, state[lane], ROUND_CONSTANTS[16 * round + lane]);
        }
        state = external_layer(b, state);
    }
    for round in 0..22 {
        state[0] = power7(b, state[0], ROUND_CONSTANTS[64 + round]);
        let sum = b.add_many(state);
        for lane in 0..16 {
            // Coefficients are constant targets, so all lanes share arithmetic gate
            // coefficients and remain packable by the standard row allocator.
            state[lane] = b.mul_const_add(F::from_canonical_u64(DIAGONAL[lane]), state[lane], sum);
        }
    }
    for round in 0..4 {
        for lane in 0..16 {
            state[lane] = power7(b, state[lane], ROUND_CONSTANTS[86 + 16 * round + lane]);
        }
        state = external_layer(b, state);
    }
    state
}

// Standalone adapter evaluator: schoolbook cubic arithmetic and dense Poseidon
// matrix multiplication provide an independent check of the optimized schedules.
#[cfg(test)]
#[path = "../../adapter/src/gates.rs"]
mod reference;

#[cfg(test)]
mod tests {
    use super::*;
    use plonky2::iop::generator::generate_partial_witness;
    use plonky2::iop::witness::{PartialWitness, WitnessWrite};
    use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
    use plonky2::plonk::config::PoseidonGoldilocksConfig as C;
    use reference::{GateKind, tests::POSEIDON_BY_KEY};

    struct Fixture {
        name: &'static str,
        parameters: Vec<u64>,
        signals: Vec<u64>,
        first_output: usize,
    }

    fn fixtures() -> Vec<Fixture> {
        let mut cases = vec![
            Fixture {
                name: "CMul",
                parameters: vec![],
                signals: vec![2, 3, 5, 7, 11, 13, 108, 202, 159],
                first_output: 6,
            },
            Fixture {
                name: "CMul",
                parameters: vec![],
                signals: vec![0, 0, MODULUS - 1, 0, 0, 1, 0, MODULUS - 1, MODULUS - 1],
                first_output: 6,
            },
            Fixture {
                name: "EvPol4",
                parameters: vec![],
                signals: vec![
                    1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 0, 1, 0, 5, 11, 8, 0, 0, 1, 3, 4,
                    5,
                ],
                first_output: 18,
            },
        ];
        let mut plain: Vec<u64> = (0..16).collect();
        plain.extend_from_slice(&POSEIDON_BY_KEY[0]);
        cases.push(Fixture {
            name: "Poseidon2_16",
            parameters: vec![],
            signals: plain,
            first_output: 16,
        });
        for (key, output) in POSEIDON_BY_KEY.iter().enumerate() {
            let mut signals: Vec<u64> = (0..16).collect();
            signals.extend_from_slice(&[(key & 1) as u64, (key >> 1) as u64]);
            signals.extend_from_slice(output);
            cases.push(Fixture {
                name: "CustPoseidon2_16",
                parameters: vec![],
                signals,
                first_output: 18,
            });
        }
        for (radix, output) in [
            (
                2,
                [
                    45,
                    60,
                    75,
                    MODULUS - 35,
                    MODULUS - 40,
                    MODULUS - 45,
                    335,
                    370,
                    405,
                    MODULUS - 265,
                    MODULUS - 290,
                    MODULUS - 315,
                ],
            ),
            (
                4,
                [
                    555,
                    630,
                    705,
                    MODULUS - 1065,
                    MODULUS - 1170,
                    MODULUS - 1275,
                    MODULUS - 385,
                    MODULUS - 410,
                    MODULUS - 435,
                    915,
                    990,
                    1065,
                ],
            ),
        ] {
            let mut signals: Vec<u64> = (1..=12).collect();
            signals.extend_from_slice(&output);
            cases.push(Fixture {
                name: "FFT4",
                parameters: vec![2, 3, 5, radix],
                signals,
                first_output: 12,
            });
        }
        for (name, width) in [("TreeSelector4", 3), ("SelectValueArity4", 4)] {
            for key in 0..4 {
                let mut signals: Vec<u64> = (1..=4 * width as u64).collect();
                let output = signals[key * width..(key + 1) * width].to_vec();
                signals.extend_from_slice(&[(key & 1) as u64, (key >> 1) as u64]);
                signals.extend_from_slice(&output);
                cases.push(Fixture {
                    name,
                    parameters: vec![],
                    signals,
                    first_output: 4 * width + 2,
                });
            }
        }
        cases
    }

    fn circuit(cases: &[Fixture]) -> Result<(CircuitData<F, C, 2>, Vec<Vec<Target>>)> {
        let mut b = Builder::new(CircuitConfig::standard_recursion_config());
        let mut targets = Vec::with_capacity(cases.len());
        for case in cases {
            GateKind::from_definition(case.name, &case.parameters)?.check(&case.signals)?;
            let wires = b.add_virtual_targets(case.signals.len());
            constrain_gate(&mut b, case.name, &case.parameters, &wires)?;
            b.register_public_inputs(&wires);
            targets.push(wires);
        }
        Ok((b.build::<C>(), targets))
    }

    fn witness(
        cases: &[Fixture],
        targets: &[Vec<Target>],
        mutation: Option<(usize, usize, u64)>,
    ) -> Result<PartialWitness<F>> {
        let mut witness = PartialWitness::new();
        for (case_index, (case, targets)) in cases.iter().zip(targets).enumerate() {
            for (index, (&target, &value)) in targets.iter().zip(&case.signals).enumerate() {
                let value = match mutation {
                    Some((ci, wi, changed)) if case_index == ci && index == wi => changed,
                    _ => value,
                };
                witness.set_target(target, F::from_canonical_u64(value))?;
            }
        }
        Ok(witness)
    }

    #[test]
    fn all_gate_families_prove_and_constrain_every_output() -> Result<()> {
        let cases = fixtures();
        let (data, targets) = circuit(&cases)?;
        let proof = data.prove(witness(&cases, &targets, None)?)?;
        data.verifier_data().verify(proof)?;
        // Reuse the built circuit to check every output and EvPol4 intermediate.
        // Contradicting an arithmetic output must fail witness generation; valid
        // inputs above additionally pass the actual proof verifier.
        for (case_index, case) in cases.iter().enumerate() {
            for index in case.first_output..case.signals.len() {
                let changed = (case.signals[index] + 1) % MODULUS;
                let mut signals = case.signals.clone();
                signals[index] = changed;
                assert!(
                    GateKind::from_definition(case.name, &case.parameters)?
                        .check(&signals)
                        .is_err()
                );
                assert!(
                    generate_partial_witness::<F, C, 2>(
                        witness(&cases, &targets, Some((case_index, index, changed)))?,
                        &data.prover_only,
                        &data.common,
                    )
                    .is_err(),
                    "{} accepted changed output {index}",
                    case.name
                );
            }
        }
        Ok(())
    }

    #[test]
    fn nonboolean_keys_fail_even_when_all_choices_are_equal() -> Result<()> {
        let mut cases = Vec::new();
        for (name, arity, first_output) in [
            ("TreeSelector4", 17, 14),
            ("SelectValueArity4", 22, 18),
            ("CustPoseidon2_16", 34, 18),
        ] {
            let mut signals = vec![0; arity];
            if name == "CustPoseidon2_16" {
                signals[18..].copy_from_slice(&reference::reference_poseidon2([0; 16]));
            }
            cases.push(Fixture {
                name,
                parameters: vec![],
                signals,
                first_output,
            });
        }
        let (data, targets) = circuit(&cases)?;
        data.verify(data.prove(witness(&cases, &targets, None)?)?)?;
        for (ci, case) in cases.iter().enumerate() {
            for index in case.first_output - 2..case.first_output {
                assert!(
                    generate_partial_witness::<F, C, 2>(
                        witness(&cases, &targets, Some((ci, index, 2)))?,
                        &data.prover_only,
                        &data.common,
                    )
                    .is_err(),
                    "{} accepted nonboolean key {index}",
                    case.name
                );
            }
        }
        Ok(())
    }

    #[test]
    fn malformed_definitions_fail_before_builder_mutation() -> Result<()> {
        let mut b = Builder::new(CircuitConfig::standard_recursion_config());
        let wires = b.add_virtual_targets(34);
        for (name, parameters, arity) in [
            ("missing", vec![], 9),
            ("CMul", vec![1], 9),
            ("CMul", vec![], 8),
            ("Poseidon2_16", vec![], 31),
            ("CustPoseidon2_16", vec![], 33),
            ("EvPol4", vec![], 26),
            ("TreeSelector4", vec![], 16),
            ("SelectValueArity4", vec![], 21),
            ("FFT4", vec![1, 1, 1], 24),
            ("FFT4", vec![1, 1, 1, 3], 24),
            ("FFT4", vec![MODULUS, 1, 1, 4], 24),
            ("FFT4", vec![1, MODULUS, 1, 2], 24),
            ("FFT4", vec![1, 1, MODULUS, 4], 24),
            ("FFT4", vec![1, 1, 1, 4, 0], 24),
            ("FFT4", vec![1, 1, 1, 2], 23),
        ] {
            let before = b.num_gates();
            assert!(constrain_gate(&mut b, name, &parameters, &wires[..arity]).is_err());
            assert_eq!(before, b.num_gates());
        }
        Ok(())
    }
}
