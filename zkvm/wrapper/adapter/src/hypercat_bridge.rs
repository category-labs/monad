//! Compilation and direct evaluation of the three-column Hypercat index.

use std::{error::Error, fmt, mem::size_of};

use hypercat::{
    CopyCell, CopyCycle, Field, GateColumn, GateTerm, Goldilocks, MlPlonkCircuit,
    MlPlonkConstraintSystem,
};

use crate::ir::{Relation, UNUSED};

pub const PUBLIC_VALUE_COUNT: usize = 68;
const WITNESS_COLUMN_COUNT: usize = 3;
const FIXED_COLUMN_COUNT: usize = 5;

// A row has exactly one equation: qM A B + qL A + qR B + qO C + qC - I = 0.
const GATE_COLUMNS: [GateColumn; 9] = [
    GateColumn::Witness(0),
    GateColumn::Witness(1),
    GateColumn::Witness(2),
    GateColumn::Fixed(0),
    GateColumn::Fixed(1),
    GateColumn::Fixed(2),
    GateColumn::Fixed(3),
    GateColumn::Fixed(4),
    GateColumn::Instance(0),
];
const GATE_FACTORS: [usize; 11] = [3, 0, 1, 4, 0, 5, 1, 6, 2, 7, 8];

#[derive(Clone, Copy, Debug)]
pub struct BridgeLimits {
    pub max_domain_rows: usize,
    pub max_wires: usize,
}

impl Default for BridgeLimits {
    fn default() -> Self {
        Self {
            max_domain_rows: 1 << 24,
            max_wires: 1 << 24,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BridgeMetrics {
    pub rows: usize,
    pub domain_rows: usize,
    pub witness_columns: usize,
    pub fixed_columns: usize,
    pub instance_columns: usize,
    pub gate_degree: usize,
    pub active_copy_width: usize,
    pub copy_cycles: usize,
    pub copy_cells: usize,
    pub active_copy_cells: usize,
    /// Bytes in the large owned index arrays, excluding the gate program and
    /// vector headers.
    pub dense_index_bytes: usize,
    pub dense_witness_bytes: usize,
    pub dense_instance_bytes: usize,
}

#[derive(Debug)]
pub enum BridgeError {
    Limits,
    Allocation,
    PublicRows,
    InvalidRow { row: usize },
    InvalidWitness,
    Gate { row: usize },
    Copy { column: usize, row: usize },
    Hypercat(hypercat::Error),
}

impl fmt::Display for BridgeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limits => write!(formatter, "relation exceeds the configured bridge limits"),
            Self::Allocation => write!(formatter, "unable to allocate bridge tables"),
            Self::PublicRows => write!(formatter, "invalid public row placement or value count"),
            Self::InvalidRow { row } => write!(formatter, "invalid wire at relation row {row}"),
            Self::InvalidWitness => {
                write!(formatter, "witness dimensions do not match the relation")
            }
            Self::Gate { row } => write!(formatter, "compiled gate failed at row {row}"),
            Self::Copy { column, row } => {
                write!(
                    formatter,
                    "compiled copy failed at column {column}, row {row}"
                )
            }
            Self::Hypercat(error) => write!(formatter, "Hypercat index error: {error:?}"),
        }
    }
}

impl Error for BridgeError {}

pub struct Bridge {
    circuit: MlPlonkCircuit<Goldilocks>,
    pub metrics: BridgeMetrics,
    wire_count: u32,
    // Sorted by row, with an index into the expected public value array.
    public_rows: [(usize, usize); PUBLIC_VALUE_COUNT],
}

impl Bridge {
    pub const fn circuit(&self) -> &MlPlonkCircuit<Goldilocks> {
        &self.circuit
    }

    /// Move the validated public index into proof preprocessing without cloning its arrays.
    pub fn into_circuit(self) -> MlPlonkCircuit<Goldilocks> {
        self.circuit
    }

    pub fn compile(relation: &Relation, limits: BridgeLimits) -> Result<Self, BridgeError> {
        let rows = relation.rows.len();
        let domain_rows = rows
            .max(2)
            .checked_next_power_of_two()
            .ok_or(BridgeError::Limits)?;
        let wire_count = relation.wire_count as usize;
        if domain_rows > limits.max_domain_rows
            || domain_rows.trailing_zeros() > Goldilocks::TWO_ADICITY
            || domain_rows > u32::MAX as usize / WITNESS_COLUMN_COUNT
            || wire_count > limits.max_wires
            || relation.raw_wire_count > relation.wire_count
        {
            return Err(BridgeError::Limits);
        }

        // Sparse placement is checked before allocating any domain-sized data.
        let public_rows = sorted_public_rows(relation)?;
        let (cycles, cells) = copy_cycles(relation)?;
        let fixed_count = FIXED_COLUMN_COUNT
            .checked_mul(domain_rows)
            .ok_or(BridgeError::Limits)?;
        let mut fixed_columns = filled_vec(fixed_count, Goldilocks::ZERO)?;
        for (index, row) in relation.rows.iter().enumerate() {
            let [a, b, c] = row.wires;
            let [qm, ql, qr, qo, qc] = row.coefficients;
            // An omitted wire denotes zero in the row IR. In the committed
            // columns its cell is free, so erase the associated monomials.
            fixed_columns[index] = zero_if(qm, a == UNUSED || b == UNUSED);
            fixed_columns[domain_rows + index] = zero_if(ql, a == UNUSED);
            fixed_columns[2 * domain_rows + index] = zero_if(qr, b == UNUSED);
            fixed_columns[3 * domain_rows + index] = zero_if(qo, c == UNUSED);
            fixed_columns[4 * domain_rows + index] = qc;
        }

        let gate_terms = [
            GateTerm::new(Goldilocks::ONE, 0, 3),
            GateTerm::new(Goldilocks::ONE, 3, 2),
            GateTerm::new(Goldilocks::ONE, 5, 2),
            GateTerm::new(Goldilocks::ONE, 7, 2),
            GateTerm::new(Goldilocks::ONE, 9, 1),
            GateTerm::new(-Goldilocks::ONE, 10, 1),
        ];
        let circuit = MlPlonkCircuit::compile(MlPlonkConstraintSystem::new(
            domain_rows,
            1,
            WITNESS_COLUMN_COUNT,
            &fixed_columns,
            &GATE_COLUMNS,
            &gate_terms,
            &GATE_FACTORS,
            &cycles,
            &cells,
        ))
        .map_err(BridgeError::Hypercat)?;

        let copy = circuit.copy_permutation();
        let metrics = BridgeMetrics {
            rows,
            domain_rows,
            witness_columns: circuit.committed_witness_columns().len(),
            fixed_columns: circuit.fixed_column_count(),
            instance_columns: circuit.instance_column_count(),
            gate_degree: circuit.gate_program().degree(),
            active_copy_width: copy.width(),
            copy_cycles: cycles.len(),
            copy_cells: cells.len(),
            active_copy_cells: copy.mapping().len(),
            dense_index_bytes: size_of::<Goldilocks>()
                * (fixed_columns.len() + copy.labels().len())
                + size_of::<usize>() * copy.mapping().len(),
            dense_witness_bytes: size_of::<Goldilocks>() * domain_rows * WITNESS_COLUMN_COUNT,
            dense_instance_bytes: size_of::<Goldilocks>() * domain_rows,
        };
        Ok(Self {
            circuit,
            metrics,
            wire_count: relation.wire_count,
            public_rows,
        })
    }

    /// Gather wire assignments into the three column-major witness tables.
    pub fn materialize_witness(
        &self,
        relation: &Relation,
        values: &[Goldilocks],
    ) -> Result<[Vec<Goldilocks>; WITNESS_COLUMN_COUNT], BridgeError> {
        if relation.rows.len() != self.metrics.rows
            || relation.wire_count != self.wire_count
            || values.len() != self.wire_count as usize
        {
            return Err(BridgeError::InvalidWitness);
        }
        let n = self.circuit.row_count();
        let mut columns = [
            Vec::<Goldilocks>::new(),
            Vec::<Goldilocks>::new(),
            Vec::<Goldilocks>::new(),
        ];
        for column in &mut columns {
            column
                .try_reserve_exact(n)
                .map_err(|_| BridgeError::Allocation)?;
        }
        for (index, row) in relation.rows.iter().enumerate() {
            for (column, wire) in columns.iter_mut().zip(row.wires) {
                let value = if wire == UNUSED {
                    Goldilocks::ZERO
                } else {
                    *values
                        .get(wire as usize)
                        .ok_or(BridgeError::InvalidRow { row: index })?
                };
                column.push(value);
            }
        }
        for column in &mut columns {
            column.resize(n, Goldilocks::ZERO);
        }
        Ok(columns)
    }

    /// Materialize the sparse instance for Hypercat's dense proving API.
    pub fn materialize_instance(
        &self,
        publics: &[Goldilocks],
    ) -> Result<Vec<Goldilocks>, BridgeError> {
        if publics.len() != PUBLIC_VALUE_COUNT {
            return Err(BridgeError::PublicRows);
        }
        let mut values = filled_vec(self.circuit.row_count(), Goldilocks::ZERO)?;
        for &(row, index) in &self.public_rows {
            values[row] = publics[index];
        }
        Ok(values)
    }

    /// Evaluate the actual compiled gate program and permutation, including
    /// domain padding. The caller supplies independent expected public values.
    pub fn check(
        &self,
        witness: &[&[Goldilocks]; WITNESS_COLUMN_COUNT],
        publics: &[Goldilocks],
    ) -> Result<(), BridgeError> {
        let n = self.circuit.row_count();
        if witness.iter().any(|column| column.len() != n) {
            return Err(BridgeError::InvalidWitness);
        }
        if publics.len() != PUBLIC_VALUE_COUNT {
            return Err(BridgeError::PublicRows);
        }

        let fixed = self.circuit.fixed_columns();
        let gate = self.circuit.gate_program();
        let mut public_rows = self.public_rows.iter().peekable();
        for row in 0..n {
            let instance = if let Some(&&(public_row, public_index)) = public_rows.peek()
                && public_row == row
            {
                public_rows.next();
                publics[public_index]
            } else {
                Goldilocks::ZERO
            };
            let columns = [
                witness[0][row],
                witness[1][row],
                witness[2][row],
                fixed[row],
                fixed[n + row],
                fixed[2 * n + row],
                fixed[3 * n + row],
                fixed[4 * n + row],
                instance,
            ];
            if !gate
                .evaluate(&columns)
                .map_err(BridgeError::Hypercat)?
                .is_zero()
            {
                return Err(BridgeError::Gate { row });
            }
        }

        let copy = self.circuit.copy_permutation();
        let log_rows = n.trailing_zeros();
        let row_mask = n - 1;
        for (slot, targets) in copy.mapping().chunks_exact(n).enumerate() {
            let column = copy.witness_columns()[slot];
            let current = witness[column];
            let base = slot * n;
            for (row, &target) in targets.iter().enumerate() {
                if target != base + row
                    && current[row]
                        != witness[copy.witness_columns()[target >> log_rows]][target & row_mask]
                {
                    return Err(BridgeError::Copy { column, row });
                }
            }
        }
        Ok(())
    }
}

fn sorted_public_rows(
    relation: &Relation,
) -> Result<[(usize, usize); PUBLIC_VALUE_COUNT], BridgeError> {
    let mut ordered: [(usize, usize); PUBLIC_VALUE_COUNT] = relation
        .public_rows
        .as_slice()
        .try_into()
        .map_err(|_| BridgeError::PublicRows)?;
    let mut seen = [false; PUBLIC_VALUE_COUNT];
    for &(row, index) in &ordered {
        let binding = relation.rows.get(row).ok_or(BridgeError::PublicRows)?;
        if index >= PUBLIC_VALUE_COUNT
            || seen[index]
            || binding.wires[0] == UNUSED
            || binding.coefficients
                != [
                    Goldilocks::ZERO,
                    Goldilocks::ONE,
                    Goldilocks::ZERO,
                    Goldilocks::ZERO,
                    Goldilocks::ZERO,
                ]
        {
            return Err(BridgeError::PublicRows);
        }
        seen[index] = true;
    }
    ordered.sort_unstable();
    if ordered.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(BridgeError::PublicRows);
    }
    Ok(ordered)
}

#[inline]
fn zero_if(value: Goldilocks, zero: bool) -> Goldilocks {
    if zero { Goldilocks::ZERO } else { value }
}

fn copy_cycles(relation: &Relation) -> Result<(Vec<CopyCycle>, Vec<CopyCell>), BridgeError> {
    let mut positions = filled_vec(relation.wire_count as usize, 0_u32)?;
    for (index, row) in relation.rows.iter().enumerate() {
        for wire in row.wires {
            if wire != UNUSED {
                let count = positions
                    .get_mut(wire as usize)
                    .ok_or(BridgeError::InvalidRow { row: index })?;
                *count += 1;
            }
        }
    }

    let mut cycles = Vec::new();
    cycles
        .try_reserve_exact(positions.iter().filter(|&&count| count >= 2).count())
        .map_err(|_| BridgeError::Allocation)?;
    let mut cell_count = 0_u32;
    for position in &mut positions {
        let count = *position;
        if count >= 2 {
            cycles.push(CopyCycle::new(cell_count as usize, count as usize));
            *position = cell_count;
            cell_count += count;
        } else {
            *position = u32::MAX;
        }
    }

    let mut cells = filled_vec(cell_count as usize, CopyCell::new(0, 0))?;
    // Fill each cycle in the same column-major order that Hypercat canonicalizes.
    for column in 0..WITNESS_COLUMN_COUNT {
        for (row_index, row) in relation.rows.iter().enumerate() {
            let wire = row.wires[column];
            if wire != UNUSED {
                let position = &mut positions[wire as usize];
                if *position != u32::MAX {
                    cells[*position as usize] = CopyCell::new(column, row_index);
                    *position += 1;
                }
            }
        }
    }
    Ok((cycles, cells))
}

fn filled_vec<T: Clone>(len: usize, value: T) -> Result<Vec<T>, BridgeError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| BridgeError::Allocation)?;
    values.resize(len, value);
    Ok(values)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Builder, Row};

    #[test]
    fn compilation_rejects_invalid_limits_and_duplicate_public_rows() {
        let mut builder = Builder::new(PUBLIC_VALUE_COUNT as u32, 128).unwrap();
        for index in 0..PUBLIC_VALUE_COUNT {
            builder.public(index as u32, index).unwrap();
        }
        let mut relation = builder.relation;
        let mut limits = BridgeLimits {
            max_domain_rows: 64,
            max_wires: PUBLIC_VALUE_COUNT,
        };
        assert!(matches!(
            Bridge::compile(&relation, limits),
            Err(BridgeError::Limits)
        ));
        limits.max_domain_rows = 128;
        limits.max_wires -= 1;
        assert!(matches!(
            Bridge::compile(&relation, limits),
            Err(BridgeError::Limits)
        ));
        limits.max_wires += 1;
        relation.public_rows[1].0 = relation.public_rows[0].0;
        assert!(matches!(
            Bridge::compile(&relation, limits),
            Err(BridgeError::PublicRows)
        ));
    }

    #[test]
    fn compiled_public_arithmetic_and_copy_checks_are_independent() {
        let publics: [Goldilocks; PUBLIC_VALUE_COUNT] =
            std::array::from_fn(|index| Goldilocks::from(index as u64 + 1));
        let mut builder = Builder::new(PUBLIC_VALUE_COUNT as u32, 128).unwrap();
        for index in 0..PUBLIC_VALUE_COUNT {
            builder.public(index as u32, index).unwrap();
        }
        let arithmetic_row = builder.relation.rows.len();
        builder
            .push(Row {
                wires: [0, UNUSED, UNUSED],
                coefficients: [
                    Goldilocks::ONE,
                    Goldilocks::ONE,
                    Goldilocks::ONE,
                    Goldilocks::ONE,
                    -Goldilocks::ONE,
                ],
                defines_output: false,
            })
            .unwrap();
        let copy_only_row = builder.relation.rows.len();
        builder
            .push(Row {
                wires: [UNUSED, 0, UNUSED],
                coefficients: [Goldilocks::ZERO; 5],
                defines_output: false,
            })
            .unwrap();
        let mut relation = builder.relation;

        let bridge = Bridge::compile(&relation, BridgeLimits::default()).unwrap();
        let mut columns = bridge.materialize_witness(&relation, &publics).unwrap();
        let dense = bridge.materialize_instance(&publics).unwrap();
        assert_eq!(&dense[..PUBLIC_VALUE_COUNT], &publics);
        assert!(
            dense[PUBLIC_VALUE_COUNT..]
                .iter()
                .all(|value| value.is_zero())
        );

        // A prover can assign any values to the omitted slots.
        columns[1][arithmetic_row] = Goldilocks::from(123_u64);
        columns[2][arithmetic_row] = Goldilocks::from(456_u64);
        bridge
            .check(&columns.each_ref().map(Vec::as_slice), &publics)
            .unwrap();

        let mut wrong_publics = publics;
        wrong_publics[3] += Goldilocks::ONE;
        assert!(matches!(
            bridge.check(&columns.each_ref().map(Vec::as_slice), &wrong_publics),
            Err(BridgeError::Gate { row: 3 })
        ));
        columns[0][arithmetic_row] += Goldilocks::ONE;
        assert!(matches!(
            bridge.check(&columns.each_ref().map(Vec::as_slice), &publics),
            Err(BridgeError::Gate { row }) if row == arithmetic_row
        ));
        columns[0][arithmetic_row] -= Goldilocks::ONE;
        columns[1][copy_only_row] += Goldilocks::ONE;
        assert!(matches!(
            bridge.check(&columns.each_ref().map(Vec::as_slice), &publics),
            Err(BridgeError::Copy { .. })
        ));
        columns[1][copy_only_row] -= Goldilocks::ONE;
        relation.rows[arithmetic_row].coefficients[1] += Goldilocks::ONE;
        let changed_index = Bridge::compile(&relation, BridgeLimits::default()).unwrap();
        assert!(matches!(
            changed_index.check(&columns.each_ref().map(Vec::as_slice), &publics),
            Err(BridgeError::Gate { row }) if row == arithmetic_row
        ));
    }
}
