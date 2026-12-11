//! Deterministic witness-independent arithmetic rows and witness placement.
use crate::Result;
use hypercat::{Field, Goldilocks as F};
use sha2::{Digest, Sha256};

pub type Wire = u32;
pub const UNUSED: Wire = u32::MAX;

/// qM*a*b + qL*a + qR*b + qO*c + qC - instance = 0.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    pub wires: [Wire; 3],
    pub coefficients: [F; 5],
    /// Only new lowering wires may be assigned, in strictly increasing order.
    pub defines_output: bool,
}

#[derive(Debug)]
pub struct Relation {
    pub rows: Vec<Row>,
    pub wire_count: u32,
    pub raw_wire_count: u32,
    /// (row, index into the 68 expected program/statement values).
    pub public_rows: Vec<(usize, usize)>,
}

impl Relation {
    /// Stable index identity over all row equations and placement, excluding witness values.
    pub fn digest(&self) -> String {
        let mut hash = Sha256::new();
        hash.update(b"monad/zisk/relation-v1\0");
        hash.update(self.raw_wire_count.to_le_bytes());
        hash.update(self.wire_count.to_le_bytes());
        hash.update((self.rows.len() as u64).to_le_bytes());
        for row in &self.rows {
            for wire in row.wires {
                hash.update(wire.to_le_bytes());
            }
            for q in row.coefficients {
                hash.update(q.as_canonical_u64().to_le_bytes());
            }
            hash.update([u8::from(row.defines_output)]);
        }
        hash.update((self.public_rows.len() as u64).to_le_bytes());
        for &(row, slot) in &self.public_rows {
            hash.update((row as u64).to_le_bytes());
            hash.update((slot as u64).to_le_bytes());
        }
        format!("{:x}", hash.finalize())
    }

    /// Assign lowering intermediates. This is generation, not relation validation.
    pub fn assign(&self, raw: &[F]) -> Result<Vec<F>> {
        if raw.len() != self.raw_wire_count as usize {
            return Err("wrong raw wire count".into());
        }
        let mut values = Vec::new();
        values.try_reserve_exact(self.wire_count as usize)?;
        values.extend_from_slice(raw);
        for row in &self.rows {
            if !row.defines_output {
                continue;
            }
            if row.wires[2] as usize != values.len() || row.coefficients[3] != -F::ONE {
                return Err("invalid witness assignment order".into());
            }
            let a = value(&values, row.wires[0])?;
            let b = value(&values, row.wires[1])?;
            let [qm, ql, qr, _, qc] = row.coefficients;
            values.push(qm * a * b + ql * a + qr * b + qc);
        }
        if values.len() != self.wire_count as usize {
            return Err("incomplete witness assignments".into());
        }
        Ok(values)
    }
}

fn value(values: &[F], wire: Wire) -> Result<F> {
    if wire == UNUSED {
        Ok(F::ZERO)
    } else {
        values
            .get(wire as usize)
            .copied()
            .ok_or_else(|| "undefined lowering wire".into())
    }
}

pub struct Builder {
    pub relation: Relation,
    max_rows: usize,
}

impl Builder {
    pub fn new(raw_wire_count: u32, max_rows: usize) -> Result<Self> {
        if raw_wire_count == 0
            || raw_wire_count == UNUSED
            || max_rows == 0
            || max_rows > 1usize << 25
        {
            return Err("invalid relation dimensions".into());
        }
        Ok(Self {
            relation: Relation {
                rows: Vec::new(),
                wire_count: raw_wire_count,
                raw_wire_count,
                public_rows: Vec::new(),
            },
            max_rows,
        })
    }

    pub fn push(&mut self, row: Row) -> Result<()> {
        if self.relation.rows.len() >= self.max_rows {
            return Err("relation row limit exceeded".into());
        }
        for wire in row.wires {
            if wire != UNUSED && wire >= self.relation.wire_count {
                return Err("row references undefined wire".into());
            }
        }
        if self.relation.rows.len() == self.relation.rows.capacity() {
            let extra = (self.max_rows - self.relation.rows.len())
                .min(self.relation.rows.capacity().max(65536));
            self.relation.rows.try_reserve_exact(extra)?;
        }
        self.relation.rows.push(row);
        Ok(())
    }

    pub fn op(&mut self, a: Wire, b: Wire, qm: F, ql: F, qr: F, qc: F) -> Result<Wire> {
        let out = self.relation.wire_count;
        if out == UNUSED - 1 {
            return Err("too many lowering wires".into());
        }
        for input in [a, b] {
            if input != UNUSED && input >= out {
                return Err("operation references undefined input".into());
            }
        }
        self.relation.wire_count += 1;
        if let Err(error) = self.push(Row {
            wires: [a, b, out],
            coefficients: [qm, ql, qr, -F::ONE, qc],
            defines_output: true,
        }) {
            self.relation.wire_count = out;
            return Err(error);
        }
        Ok(out)
    }

    pub fn linear(&mut self, a: Wire, b: Wire, qa: F, qb: F, c: F) -> Result<Wire> {
        self.op(a, b, F::ZERO, qa, qb, c)
    }
    pub fn add(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        self.linear(a, b, F::ONE, F::ONE, F::ZERO)
    }
    pub fn sub(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        self.linear(a, b, F::ONE, -F::ONE, F::ZERO)
    }
    pub fn mul(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        self.op(a, b, F::ONE, F::ZERO, F::ZERO, F::ZERO)
    }
    pub fn equal(&mut self, a: Wire, b: Wire) -> Result<()> {
        self.push(Row {
            wires: [a, b, UNUSED],
            coefficients: [F::ZERO, F::ONE, -F::ONE, F::ZERO, F::ZERO],
            defines_output: false,
        })
    }
    pub fn constant(&mut self, a: Wire, expected: F) -> Result<()> {
        self.push(Row {
            wires: [a, UNUSED, UNUSED],
            coefficients: [F::ZERO, F::ONE, F::ZERO, F::ZERO, -expected],
            defines_output: false,
        })
    }
    pub fn boolean(&mut self, a: Wire) -> Result<()> {
        self.push(Row {
            wires: [a, a, UNUSED],
            coefficients: [F::ONE, -F::ONE, F::ZERO, F::ZERO, F::ZERO],
            defines_output: false,
        })
    }
    pub fn public(&mut self, wire: Wire, slot: usize) -> Result<()> {
        let row = self.relation.rows.len();
        self.push(Row {
            wires: [wire, UNUSED, UNUSED],
            coefficients: [F::ZERO, F::ONE, F::ZERO, F::ZERO, F::ZERO],
            defines_output: false,
        })?;
        self.relation.public_rows.push((row, slot));
        Ok(())
    }
    pub fn select(&mut self, bit: Wire, a: Wire, b: Wire) -> Result<Wire> {
        let delta = self.sub(b, a)?;
        let product = self.mul(bit, delta)?;
        self.add(a, product)
    }
    pub fn select4(&mut self, bits: [Wire; 2], values: [Wire; 4]) -> Result<Wire> {
        let lo = self.select(bits[0], values[0], values[1])?;
        let hi = self.select(bits[0], values[2], values[3])?;
        self.select(bits[1], lo, hi)
    }
}
