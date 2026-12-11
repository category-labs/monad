//! Independent evaluator for the custom gates emitted by FinalCompressed.
//!
//! Signal order was checked by matching section-5 wires through the primary
//! R1CS wire-to-label map to the pinned Circom diagnostic symbol table. The
//! source equations come from ProofMan 8db05c95d94d40ddb08547afc6b96d36a541a869
//! under setup/stark-recurser/stark2circom/circom_verifier/circuits.gl.

use crate::poseidon2_constants::{DIAGONAL, ROUND_CONSTANTS};
use std::fmt;

const MODULUS: u64 = 0xffff_ffff_0000_0001;
type Cubic = [u64; 3];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GateKind {
    Cmul,
    Poseidon2,
    CustPoseidon2,
    EvPol4,
    Fft4 {
        first_w: u64,
        inc_w: u64,
        scale: u64,
        kind: u64,
    },
    TreeSelector4,
    SelectValueArity4,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GateError {
    UnknownTemplate,
    InvalidParameters,
    WrongArity { expected: usize, actual: usize },
    NonCanonicalSignal,
    NonBooleanKey,
    OutputMismatch,
}

impl fmt::Display for GateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownTemplate => f.write_str("unsupported custom-gate template"),
            Self::InvalidParameters => f.write_str("invalid custom-gate parameters"),
            Self::WrongArity { expected, actual } => {
                write!(f, "expected {expected} gate signals, got {actual}")
            }
            Self::NonCanonicalSignal => f.write_str("custom-gate signal is outside Goldilocks"),
            Self::NonBooleanKey => f.write_str("custom-gate selector key is not Boolean"),
            Self::OutputMismatch => f.write_str("custom-gate output does not match its inputs"),
        }
    }
}

impl std::error::Error for GateError {}

impl GateKind {
    pub fn from_definition(name: &str, parameters: &[u64]) -> Result<Self, GateError> {
        let gate = match name {
            "CMul" => Self::Cmul,
            "Poseidon2_16" => Self::Poseidon2,
            "CustPoseidon2_16" => Self::CustPoseidon2,
            "EvPol4" => Self::EvPol4,
            "FFT4" => {
                // ProofMan's aggregation consumes serialized parameters in
                // this order, which differs from the Circom declaration.
                let &[first_w, inc_w, scale, kind] = parameters else {
                    return Err(GateError::InvalidParameters);
                };
                let gate = Self::Fft4 {
                    first_w,
                    inc_w,
                    scale,
                    kind,
                };
                gate.check_fft_parameters()?;
                return Ok(gate);
            }
            "TreeSelector4" => Self::TreeSelector4,
            "SelectValueArity4" => Self::SelectValueArity4,
            _ => return Err(GateError::UnknownTemplate),
        };
        if parameters.is_empty() {
            Ok(gate)
        } else {
            Err(GateError::InvalidParameters)
        }
    }

    pub const fn arity(&self) -> usize {
        match self {
            Self::Cmul => 9,
            Self::Poseidon2 => 32,
            Self::CustPoseidon2 => 34,
            Self::EvPol4 => 27,
            Self::Fft4 { .. } => 24,
            Self::TreeSelector4 => 17,
            Self::SelectValueArity4 => 22,
        }
    }

    /// Validate one application against the equations of the source gate.
    pub fn check(&self, signals: &[u64]) -> Result<(), GateError> {
        if signals.len() != self.arity() {
            return Err(GateError::WrongArity {
                expected: self.arity(),
                actual: signals.len(),
            });
        }
        if signals.iter().any(|&value| value >= MODULUS) {
            return Err(GateError::NonCanonicalSignal);
        }
        let matches = match *self {
            Self::Cmul => cubic_mul(cubic(&signals[..3]), cubic(&signals[3..6])) == signals[6..],
            Self::Poseidon2 => poseidon2(signals[..16].try_into().unwrap()) == signals[16..],
            Self::CustPoseidon2 => {
                let key = selector_key(signals[16], signals[17])?;
                let mut input = [0; 16];
                let mut next = 1;
                for (group, target) in input.chunks_exact_mut(4).enumerate() {
                    let source = if group == key {
                        0
                    } else {
                        let source = next;
                        next += 1;
                        source
                    };
                    target.copy_from_slice(&signals[4 * source..4 * (source + 1)]);
                }
                poseidon2(input) == signals[18..]
            }
            Self::EvPol4 => check_evpol4(signals),
            Self::Fft4 {
                first_w,
                inc_w,
                scale,
                kind,
            } => {
                self.check_fft_parameters()?;
                fft4(signals, first_w, inc_w, scale, kind)
            }
            Self::TreeSelector4 => check_selector::<3>(signals)?,
            Self::SelectValueArity4 => check_selector::<4>(signals)?,
        };
        if matches {
            Ok(())
        } else {
            Err(GateError::OutputMismatch)
        }
    }

    fn check_fft_parameters(&self) -> Result<(), GateError> {
        if let Self::Fft4 {
            first_w,
            inc_w,
            scale,
            kind,
        } = *self
            && (!matches!(kind, 2 | 4)
                || first_w >= MODULUS
                || inc_w >= MODULUS
                || scale >= MODULUS)
        {
            return Err(GateError::InvalidParameters);
        }
        Ok(())
    }
}

fn add(a: u64, b: u64) -> u64 {
    ((a as u128 + b as u128) % MODULUS as u128) as u64
}

fn sub(a: u64, b: u64) -> u64 {
    ((a as u128 + MODULUS as u128 - b as u128) % MODULUS as u128) as u64
}

fn mul(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % MODULUS as u128) as u64
}

fn cubic(words: &[u64]) -> Cubic {
    words.try_into().unwrap()
}

fn cubic_add(a: Cubic, b: Cubic) -> Cubic {
    [add(a[0], b[0]), add(a[1], b[1]), add(a[2], b[2])]
}

fn cubic_mul(a: Cubic, b: Cubic) -> Cubic {
    // Schoolbook convolution in Goldilocks[u]/(u^3-u-1).
    let mut product = [0; 5];
    for (i, a) in a.into_iter().enumerate() {
        for (j, b) in b.into_iter().enumerate() {
            product[i + j] = add(product[i + j], mul(a, b));
        }
    }
    [
        add(product[0], product[3]),
        add(add(product[1], product[3]), product[4]),
        add(product[2], product[4]),
    ]
}

fn check_evpol4(signals: &[u64]) -> bool {
    let coefficients = &signals[..15];
    let x = cubic(&signals[15..18]);
    let square = cubic_mul(x, x);
    let hi = cubic_add(
        cubic_add(
            cubic_mul(cubic(&coefficients[12..15]), square),
            cubic_mul(cubic(&coefficients[9..12]), x),
        ),
        cubic(&coefficients[6..9]),
    );
    // Evaluate the final output with Horner's rule independently of the
    // intermediates. The lowerer can use the source's Estrin schedule.
    let mut out = [0; 3];
    for coefficient in coefficients.rchunks_exact(3) {
        out = cubic_add(cubic_mul(out, x), cubic(coefficient));
    }
    out == signals[18..21] && square == signals[21..24] && hi == signals[24..27]
}

fn selector_key(low: u64, high: u64) -> Result<usize, GateError> {
    if low > 1 || high > 1 {
        return Err(GateError::NonBooleanKey);
    }
    Ok((low + 2 * high) as usize)
}

fn check_selector<const WIDTH: usize>(signals: &[u64]) -> Result<bool, GateError> {
    let end = 4 * WIDTH;
    let index = selector_key(signals[end], signals[end + 1])?;
    Ok(signals[index * WIDTH..(index + 1) * WIDTH] == signals[end + 2..])
}

fn fft4(signals: &[u64], first_w: u64, inc_w: u64, scale: u64, kind: u64) -> bool {
    for coordinate in 0..3 {
        let a = signals[coordinate];
        let b = signals[3 + coordinate];
        let c = signals[6 + coordinate];
        let d = signals[9 + coordinate];
        let expected = if kind == 4 {
            let b_scaled = mul(b, mul(first_w, first_w));
            let even = add(a, b_scaled);
            let odd = sub(a, b_scaled);
            let c_scaled = mul(c, first_w);
            let d_scaled = mul(d, mul(first_w, mul(first_w, first_w)));
            let plus = add(c_scaled, d_scaled);
            let minus = mul(sub(c_scaled, d_scaled), inc_w);
            [
                add(even, plus),
                add(odd, minus),
                sub(even, plus),
                sub(odd, minus),
            ]
        } else {
            let b_scaled = mul(b, first_w);
            let d_scaled = mul(d, mul(first_w, inc_w));
            [
                add(a, b_scaled),
                sub(a, b_scaled),
                add(c, d_scaled),
                sub(c, d_scaled),
            ]
        };
        for (row, value) in expected.into_iter().enumerate() {
            if mul(scale, value) != signals[12 + 3 * row + coordinate] {
                return false;
            }
        }
    }
    true
}

fn seventh_power(value: u64) -> u64 {
    (0..7).fold(1, |accumulator, _| mul(accumulator, value))
}

fn external_layer(state: [u64; 16]) -> [u64; 16] {
    const M4: [[u64; 4]; 4] = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]];
    let mut products = [0; 16];
    let mut sums = [0; 4];
    for block in 0..4 {
        for row in 0..4 {
            let value = M4[row]
                .iter()
                .zip(&state[block * 4..(block + 1) * 4])
                .fold(0, |sum, (&coefficient, &input)| {
                    add(sum, mul(coefficient, input))
                });
            products[block * 4 + row] = value;
            sums[row] = add(sums[row], value);
        }
    }
    std::array::from_fn(|index| add(products[index], sums[index % 4]))
}

fn poseidon2(input: [u64; 16]) -> [u64; 16] {
    let mut state = external_layer(input);
    for constants in ROUND_CONSTANTS[..64].chunks_exact(16) {
        for (value, &constant) in state.iter_mut().zip(constants) {
            *value = seventh_power(add(*value, constant));
        }
        state = external_layer(state);
    }
    for &constant in &ROUND_CONSTANTS[64..86] {
        state[0] = seventh_power(add(state[0], constant));
        let sum = state.into_iter().fold(0, add);
        for (value, diagonal) in state.iter_mut().zip(DIAGONAL) {
            *value = add(sum, mul(*value, diagonal));
        }
    }
    for constants in ROUND_CONSTANTS[86..].chunks_exact(16) {
        for (value, &constant) in state.iter_mut().zip(constants) {
            *value = seventh_power(add(*value, constant));
        }
        state = external_layer(state);
    }
    state
}

#[cfg(test)]
pub(crate) fn reference_poseidon2(input: [u64; 16]) -> [u64; 16] {
    poseidon2(input)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    // Synthetic input 0..15 run through the pinned native CustPoseidon2_16
    // export for each selector key. Key 0 also gives the plain permutation.
    pub(crate) const POSEIDON_BY_KEY: [[u64; 16]; 4] = [
        [
            0x85c54702470d9756,
            0xaa53c7a7d52d9898,
            0x285128096efb0dd7,
            0xf3fde5edd3050ac8,
            0xc7b65efd040df908,
            0x4be3f6c467f57ae9,
            0x274e9a67b41754fb,
            0x0f7d39cd5de94dac,
            0xd0224b9794d0b78c,
            0x372f6139570042e1,
            0xce6e8a93dc4ec26c,
            0xace65e30a4daf7af,
            0x016f2824cc1ba3db,
            0x2e8f3af37c434dec,
            0xc80831bb6e09da01,
            0x3a7d670bf1a86ee8,
        ],
        [
            0xedae1eebd4f515f8,
            0xc2f1c1c0baf86bb1,
            0xd804ed6686609b57,
            0xaee19470e0c7740b,
            0xf35b7523e76f845c,
            0x0f57f7082aea54cc,
            0x176065e172e34267,
            0x35fbadcc0ab76ba8,
            0x65fc2b1e6554b8ea,
            0x8f39ebe0410fe99d,
            0x25eb288664b3ed3c,
            0xdae565f622cec89c,
            0xaa15c794f1725d36,
            0x7755e6813e9ca0ee,
            0xb978af063053cdca,
            0xa026f3a54adeb587,
        ],
        [
            0x6d313fd18f1b26d2,
            0xd63c6b7873446d1f,
            0xfe45f3409e972d8e,
            0x52671ee437018f6e,
            0x6dfc9fc874807b83,
            0xf64b05a07c053982,
            0x11e01a3d3fb9d9e7,
            0x4093a72f6353a52a,
            0x199e95eb9fc640c7,
            0xddafea693bea9871,
            0x9367c269fead3f62,
            0x01bdb95828ecd563,
            0xa822d201b6d4ea4c,
            0x9f1c19d80face2fe,
            0xd104a2c421ba741f,
            0xb7f3df7d928c4f2d,
        ],
        [
            0xa02c1f6fe93cd8e4,
            0xa465ed2b77a0c3a7,
            0x598cefeccf378c75,
            0xf3e1c8067e489aeb,
            0x8209cc40a47a35d7,
            0x343215c9daf0c55f,
            0xed349290f562bd80,
            0x3b33d7c925b10dbe,
            0x0e4c710850b2f707,
            0x8098f15ef51abd5b,
            0x08badc5809e4d54f,
            0x1167a8ca4dce8b06,
            0x978975345a649948,
            0xba1951830aa6dea6,
            0x1da3e8fd0dbae5a2,
            0x86e9259e17b3e629,
        ],
    ];

    #[test]
    fn native_poseidon_vectors_and_conditional_wire_order() {
        let mut plain = [0; 32];
        for (i, word) in plain[..16].iter_mut().enumerate() {
            *word = i as u64;
        }
        plain[16..].copy_from_slice(&POSEIDON_BY_KEY[0]);
        assert_eq!(GateKind::Poseidon2.check(&plain), Ok(()));
        plain[31] ^= 1;
        assert_eq!(
            GateKind::Poseidon2.check(&plain),
            Err(GateError::OutputMismatch)
        );

        let mut conditional = [0; 34];
        conditional[..16].copy_from_slice(&plain[..16]);
        for (key, output) in POSEIDON_BY_KEY.iter().enumerate() {
            conditional[16] = (key & 1) as u64;
            conditional[17] = (key >> 1) as u64;
            conditional[18..].copy_from_slice(output);
            assert_eq!(GateKind::CustPoseidon2.check(&conditional), Ok(()));
            conditional[18] ^= 1;
            assert_eq!(
                GateKind::CustPoseidon2.check(&conditional),
                Err(GateError::OutputMismatch)
            );
        }
        conditional[17] = 2;
        assert_eq!(
            GateKind::CustPoseidon2.check(&conditional),
            Err(GateError::NonBooleanKey)
        );
    }

    #[test]
    fn cubic_multiplication_and_polynomial_intermediates() {
        let cmul = [0, 0, MODULUS - 1, 0, 0, 1, 0, MODULUS - 1, MODULUS - 1];
        assert_eq!(GateKind::Cmul.check(&cmul), Ok(()));
        let mut evpol = [
            1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, // coefficients
            0, 1, 0, // x
            5, 11, 8, // out
            0, 0, 1, // s
            3, 4, 5, // acc
        ];
        assert_eq!(GateKind::EvPol4.check(&evpol), Ok(()));
        for index in 18..27 {
            evpol[index] ^= 1;
            assert_eq!(
                GateKind::EvPol4.check(&evpol),
                Err(GateError::OutputMismatch)
            );
            evpol[index] ^= 1;
        }
    }

    #[test]
    fn fft_types_and_serialized_parameter_order() {
        let input = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
        let outputs = [
            [
                45,
                60,
                75,
                18446744069414584286,
                18446744069414584281,
                18446744069414584276,
                335,
                370,
                405,
                18446744069414584056,
                18446744069414584031,
                18446744069414584006,
            ],
            [
                555,
                630,
                705,
                18446744069414583256,
                18446744069414583151,
                18446744069414583046,
                18446744069414583936,
                18446744069414583911,
                18446744069414583886,
                915,
                990,
                1065,
            ],
        ];
        let mut words = [0; 24];
        words[..12].copy_from_slice(&input);
        for (kind, output) in [2, 4].into_iter().zip(outputs) {
            let gate = GateKind::from_definition("FFT4", &[2, 3, 5, kind]).unwrap();
            words[12..].copy_from_slice(&output);
            assert_eq!(gate.check(&words), Ok(()));
            words[23] ^= 1;
            assert_eq!(gate.check(&words), Err(GateError::OutputMismatch));
        }
    }

    #[test]
    fn both_selectors_enforce_boolean_keys_and_every_output() {
        for (gate, width) in [
            (GateKind::TreeSelector4, 3),
            (GateKind::SelectValueArity4, 4),
        ] {
            let end = 4 * width;
            let mut words: Vec<_> = (0..gate.arity() as u64).collect();
            for key in 0..4 {
                words[end] = (key & 1) as u64;
                words[end + 1] = (key >> 1) as u64;
                for coordinate in 0..width {
                    words[end + 2 + coordinate] = words[key * width + coordinate];
                }
                assert_eq!(gate.check(&words), Ok(()));
                words[end + 1 + width] ^= 1;
                assert_eq!(gate.check(&words), Err(GateError::OutputMismatch));
            }
            words[end] = 2;
            assert_eq!(gate.check(&words), Err(GateError::NonBooleanKey));
            words[end] = 0;
            words[end + 1] = 2;
            assert_eq!(gate.check(&words), Err(GateError::NonBooleanKey));
        }
    }

    #[test]
    fn rejects_malformed_definitions_and_wires() {
        for (name, parameters, result) in [
            ("missing", &[][..], GateError::UnknownTemplate),
            ("CMul", &[1], GateError::InvalidParameters),
            ("FFT4", &[1, 1, 1], GateError::InvalidParameters),
            ("FFT4", &[1, 1, 1, 3], GateError::InvalidParameters),
            ("FFT4", &[MODULUS, 1, 1, 4], GateError::InvalidParameters),
        ] {
            assert_eq!(GateKind::from_definition(name, parameters), Err(result));
        }
        assert_eq!(
            GateKind::Cmul.check(&[0; 8]),
            Err(GateError::WrongArity {
                expected: 9,
                actual: 8
            })
        );
        let mut signals = [0; 9];
        signals[8] = MODULUS;
        assert_eq!(
            GateKind::Cmul.check(&signals),
            Err(GateError::NonCanonicalSignal)
        );
    }
}
