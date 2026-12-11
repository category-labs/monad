//! Exact three-column lowering of the pinned extended-R1CS gate registry.
use crate::{
    Result,
    gates::GateKind,
    ir::{Builder, Relation, Row, UNUSED, Wire},
    poseidon2_constants::{DIAGONAL, ROUND_CONSTANTS},
    r1cs::{R1cs, Term},
};
use hypercat::{Field, Goldilocks as F};

pub fn compile(source: &R1cs, flag_wire: Wire, max_rows: usize) -> Result<Relation> {
    if source.header.public_output_count != 68
        || source.header.public_input_count != 0
        || flag_wire >= source.header.wire_count
    {
        return Err("unsupported verifier interface".into());
    }
    let mut builder = Builder::new(source.header.wire_count, max_rows)?;
    builder.constant(0, F::ONE)?;
    builder.constant(flag_wire, F::ONE)?;
    for slot in 0..68 {
        builder.public(slot as u32 + 1, slot)?;
    }
    for constraint in &source.constraints {
        let a = lc(
            &mut builder,
            &source.terms[constraint.a.start as usize..constraint.a.end as usize],
        )?;
        let b = lc(
            &mut builder,
            &source.terms[constraint.b.start as usize..constraint.b.end as usize],
        )?;
        let c = lc(
            &mut builder,
            &source.terms[constraint.c.start as usize..constraint.c.end as usize],
        )?;
        builder.push(Row {
            wires: [a, b, c],
            coefficients: [F::ONE, F::ZERO, F::ZERO, -F::ONE, F::ZERO],
            defines_output: false,
        })?;
    }
    for application in &source.gate_applications {
        let definition = &source.gate_definitions[application.definition as usize];
        let kind = GateKind::from_definition(&definition.name, &definition.parameters)?;
        let wires =
            &source.gate_wires[application.wires.start as usize..application.wires.end as usize];
        lower_gate(&mut builder, &kind, wires)?;
    }
    Ok(builder.relation)
}

fn lc(builder: &mut Builder, terms: &[Term]) -> Result<Wire> {
    let constant = terms
        .iter()
        .filter(|t| t.wire == 0)
        .fold(F::ZERO, |acc, t| acc + t.coefficient);
    let mut iter = terms
        .iter()
        .filter(|t| t.wire != 0 && t.coefficient != F::ZERO);
    let mut accumulator = match iter.next() {
        Some(term) if term.coefficient == F::ONE && constant == F::ZERO => term.wire,
        Some(term) => builder.linear(term.wire, UNUSED, term.coefficient, F::ZERO, constant)?,
        None if constant == F::ZERO => return Ok(UNUSED),
        None => return builder.linear(UNUSED, UNUSED, F::ZERO, F::ZERO, constant),
    };
    for term in iter {
        accumulator = builder.linear(accumulator, term.wire, F::ONE, term.coefficient, F::ZERO)?;
    }
    Ok(accumulator)
}

pub fn lower_gate(b: &mut Builder, kind: &GateKind, w: &[Wire]) -> Result<()> {
    if w.len() != kind.arity() {
        return Err("custom gate wire arity mismatch".into());
    }
    if let GateKind::Fft4 {
        first_w,
        inc_w,
        scale,
        kind,
    } = *kind
    {
        GateKind::from_definition("FFT4", &[first_w, inc_w, scale, kind])?;
    }
    match *kind {
        GateKind::Cmul => {
            let out = cmul(b, w[0..3].try_into()?, w[3..6].try_into()?)?;
            equal_slice(b, &out, &w[6..9])?;
        }
        GateKind::Poseidon2 => {
            let out = poseidon(b, w[..16].try_into()?)?;
            equal_slice(b, &out, &w[16..32])?;
        }
        GateKind::CustPoseidon2 => {
            let bits = [w[16], w[17]];
            b.boolean(bits[0])?;
            b.boolean(bits[1])?;
            // Insert input block 0 at the selected position; shift intervening blocks left.
            const ORDER: [[usize; 4]; 4] = [[0, 1, 2, 3], [1, 0, 2, 3], [1, 2, 0, 3], [1, 2, 3, 0]];
            let mut state = [UNUSED; 16];
            for block in 0..4 {
                for lane in 0..4 {
                    let choices = core::array::from_fn(|key| w[4 * ORDER[key][block] + lane]);
                    state[4 * block + lane] = b.select4(bits, choices)?;
                }
            }
            let out = poseidon(b, state)?;
            equal_slice(b, &out, &w[18..34])?;
        }
        GateKind::EvPol4 => {
            let x = w[15..18].try_into()?;
            let s = cmul(b, x, x)?;
            let c3x = cmul(b, w[9..12].try_into()?, x)?;
            let lo_hi = add3(b, c3x, w[6..9].try_into()?)?;
            let c4s = cmul(b, w[12..15].try_into()?, s)?;
            let acc = add3(b, c4s, lo_hi)?;
            let c1x = cmul(b, w[3..6].try_into()?, x)?;
            let lo = add3(b, c1x, w[0..3].try_into()?)?;
            let acc_s = cmul(b, acc, s)?;
            let out = add3(b, acc_s, lo)?;
            equal_slice(b, &out, &w[18..21])?;
            equal_slice(b, &s, &w[21..24])?;
            equal_slice(b, &acc, &w[24..27])?;
        }
        GateKind::Fft4 {
            first_w,
            inc_w,
            scale,
            kind,
        } => {
            let f = F::from(first_w);
            let inc = F::from(inc_w);
            let scale = F::from(scale);
            let f2 = f * f;
            for lane in 0..3 {
                let x = [w[lane], w[3 + lane], w[6 + lane], w[9 + lane]];
                let out = if kind == 4 {
                    let a = b.linear(x[0], x[1], scale, scale * f2, F::ZERO)?;
                    let c = b.linear(x[0], x[1], scale, -scale * f2, F::ZERO)?;
                    let d = b.linear(x[2], x[3], scale * f, scale * f * f2, F::ZERO)?;
                    let e =
                        b.linear(x[2], x[3], scale * f * inc, -scale * f * f2 * inc, F::ZERO)?;
                    [b.add(a, d)?, b.add(c, e)?, b.sub(a, d)?, b.sub(c, e)?]
                } else if kind == 2 {
                    [
                        b.linear(x[0], x[1], scale, scale * f, F::ZERO)?,
                        b.linear(x[0], x[1], scale, -scale * f, F::ZERO)?,
                        b.linear(x[2], x[3], scale, scale * f * inc, F::ZERO)?,
                        b.linear(x[2], x[3], scale, -scale * f * inc, F::ZERO)?,
                    ]
                } else {
                    return Err("unsupported FFT4 kind".into());
                };
                for j in 0..4 {
                    b.equal(out[j], w[12 + 3 * j + lane])?;
                }
            }
        }
        GateKind::TreeSelector4 | GateKind::SelectValueArity4 => {
            let width = if matches!(kind, GateKind::TreeSelector4) {
                3
            } else {
                4
            };
            let bits = [w[4 * width], w[4 * width + 1]];
            b.boolean(bits[0])?;
            b.boolean(bits[1])?;
            for lane in 0..width {
                let out = b.select4(
                    bits,
                    [
                        w[lane],
                        w[width + lane],
                        w[2 * width + lane],
                        w[3 * width + lane],
                    ],
                )?;
                b.equal(out, w[4 * width + 2 + lane])?;
            }
        }
    }
    Ok(())
}

fn equal_slice(b: &mut Builder, left: &[Wire], right: &[Wire]) -> Result<()> {
    if left.len() != right.len() {
        return Err("gate output length mismatch".into());
    }
    for (&a, &c) in left.iter().zip(right) {
        b.equal(a, c)?;
    }
    Ok(())
}

fn add3(b: &mut Builder, a: [Wire; 3], c: [Wire; 3]) -> Result<[Wire; 3]> {
    Ok([b.add(a[0], c[0])?, b.add(a[1], c[1])?, b.add(a[2], c[2])?])
}

fn cmul(b: &mut Builder, x: [Wire; 3], y: [Wire; 3]) -> Result<[Wire; 3]> {
    let x01 = b.add(x[0], x[1])?;
    let y01 = b.add(y[0], y[1])?;
    let x02 = b.add(x[0], x[2])?;
    let y02 = b.add(y[0], y[2])?;
    let x12 = b.add(x[1], x[2])?;
    let y12 = b.add(y[1], y[2])?;
    let a = b.mul(x01, y01)?;
    let c = b.mul(x02, y02)?;
    let d = b.mul(x12, y12)?;
    let e = b.mul(x[0], y[0])?;
    let f = b.mul(x[1], y[1])?;
    let g = b.mul(x[2], y[2])?;
    let h = b.sub(e, f)?;
    let dh = b.add(d, h)?;
    let out0 = b.sub(dh, g)?;
    let ad = b.add(a, d)?;
    let ad2f = b.linear(ad, f, F::ONE, -F::from(2), F::ZERO)?;
    let out1 = b.sub(ad2f, e)?;
    let out2 = b.sub(c, h)?;
    Ok([out0, out1, out2])
}

fn power7(b: &mut Builder, x: Wire, constant: u64) -> Result<Wire> {
    let t = b.linear(x, UNUSED, F::ONE, F::ZERO, F::from(constant))?;
    let t2 = b.mul(t, t)?;
    let t3 = b.mul(t2, t)?;
    let t6 = b.mul(t3, t3)?;
    b.mul(t6, t)
}

fn m4(b: &mut Builder, x: [Wire; 4]) -> Result<[Wire; 4]> {
    let t0 = b.add(x[0], x[1])?;
    let t1 = b.add(x[2], x[3])?;
    let t2 = b.linear(x[1], t1, F::from(2), F::ONE, F::ZERO)?;
    let t3 = b.linear(x[3], t0, F::from(2), F::ONE, F::ZERO)?;
    let t4 = b.linear(t1, t3, F::from(4), F::ONE, F::ZERO)?;
    let t5 = b.linear(t0, t2, F::from(4), F::ONE, F::ZERO)?;
    let t6 = b.add(t3, t5)?;
    let t7 = b.add(t2, t4)?;
    Ok([t6, t5, t7, t4])
}

fn external(b: &mut Builder, state: [Wire; 16]) -> Result<[Wire; 16]> {
    let mut mat = [UNUSED; 16];
    for block in 0..4 {
        mat[4 * block..4 * block + 4]
            .copy_from_slice(&m4(b, state[4 * block..4 * block + 4].try_into()?)?);
    }
    let mut sums = [UNUSED; 4];
    for lane in 0..4 {
        let lo = b.add(mat[lane], mat[4 + lane])?;
        let hi = b.add(mat[8 + lane], mat[12 + lane])?;
        sums[lane] = b.add(lo, hi)?;
    }
    let mut out = [UNUSED; 16];
    for i in 0..16 {
        out[i] = b.add(mat[i], sums[i % 4])?;
    }
    Ok(out)
}

fn poseidon(b: &mut Builder, initial: [Wire; 16]) -> Result<[Wire; 16]> {
    let mut state = external(b, initial)?;
    for round in 0..4 {
        for lane in 0..16 {
            state[lane] = power7(b, state[lane], ROUND_CONSTANTS[16 * round + lane])?;
        }
        state = external(b, state)?;
    }
    for round in 0..22 {
        state[0] = power7(b, state[0], ROUND_CONSTANTS[64 + round])?;
        let mut sum = state[0];
        for &wire in &state[1..] {
            sum = b.add(sum, wire)?;
        }
        for lane in 0..16 {
            state[lane] = b.linear(state[lane], sum, F::from(DIAGONAL[lane]), F::ONE, F::ZERO)?;
        }
    }
    for round in 0..4 {
        for lane in 0..16 {
            state[lane] = power7(b, state[lane], ROUND_CONSTANTS[86 + 16 * round + lane])?;
        }
        state = external(b, state)?;
    }
    Ok(state)
}
