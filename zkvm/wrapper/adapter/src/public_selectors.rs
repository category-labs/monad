//! Experimental direct MLE evaluation of registered public selector columns.
//!
//! Compilation interns identical aligned subtrees, sharing them across columns.
//! Only compilation uses hashing and allocation. Evaluation executes a flat,
//! topologically ordered interpolation program in caller-owned scratch.
//! This is not yet connected to the wrapper proof protocol.

use std::{collections::HashMap, mem::size_of};

use hypercat::{ExtensionField, Goldilocks, GoldilocksQuadratic};

use crate::Result;

#[derive(Clone, Copy)]
struct Interpolation {
    low: u32,
    high: u32,
    output: u32,
    coordinate: u32,
}

/// Constructed from the exact public columns, never from prover-supplied advice.
pub struct PublicSelectorProgram {
    log_rows: u32,
    slots: usize,
    constants: Vec<(u32, Goldilocks)>,
    operations: Vec<Interpolation>,
    roots: Vec<u32>,
}

impl PublicSelectorProgram {
    /// Compile equal-length, power-of-two columns. `max_slots` bounds retained
    /// program complexity; incompressible columns fail instead of silently
    /// imposing a dense evaluation path. Compilation itself scans every row.
    pub fn compile(columns: &[&[Goldilocks]], max_slots: usize) -> Result<Self> {
        let rows = columns.first().ok_or("no selector columns")?.len();
        if !rows.is_power_of_two() || columns.iter().any(|column| column.len() != rows) {
            return Err("selector column dimensions differ or are not a power of two".into());
        }
        let mut program = Self {
            log_rows: rows.trailing_zeros(),
            slots: 0,
            constants: Vec::new(),
            operations: Vec::new(),
            roots: Vec::with_capacity(columns.len()),
        };
        let mut constants = HashMap::new();
        // A pair may mean different polynomials at different coordinates.
        let mut levels: Vec<HashMap<(u32, u32), u32>> =
            (0..program.log_rows).map(|_| HashMap::new()).collect();
        let mut ids = vec![0u32; rows];
        for column in columns {
            for (id, value) in ids.iter_mut().zip(*column) {
                let canonical = value.as_canonical_u64();
                *id = match constants.get(&canonical) {
                    Some(&id) => id,
                    None => {
                        let id = program.new_slot(max_slots)?;
                        program.constants.push((id, Goldilocks::from(canonical)));
                        constants.insert(canonical, id);
                        id
                    }
                };
            }
            let mut active = rows;
            for (coordinate, level) in levels.iter_mut().enumerate() {
                for row in 0..active / 2 {
                    let low = ids[2 * row];
                    let high = ids[2 * row + 1];
                    ids[row] = if low == high {
                        low
                    } else if let Some(&id) = level.get(&(low, high)) {
                        id
                    } else {
                        let output = program.new_slot(max_slots)?;
                        program.operations.push(Interpolation {
                            low,
                            high,
                            output,
                            coordinate: coordinate as u32,
                        });
                        level.insert((low, high), output);
                        output
                    };
                }
                active /= 2;
            }
            program.roots.push(ids[0]);
        }
        Ok(program)
    }

    fn new_slot(&mut self, max_slots: usize) -> Result<u32> {
        if self.slots >= max_slots || self.slots >= u32::MAX as usize {
            return Err("selector program exceeds slot limit".into());
        }
        let id = self.slots as u32;
        self.slots += 1;
        Ok(id)
    }

    pub const fn scratch_elements(&self) -> usize {
        self.slots
    }

    pub fn operation_count(&self) -> usize {
        self.operations.len()
    }

    pub fn constant_count(&self) -> usize {
        self.constants.len()
    }

    /// Heap capacities only; excludes vector headers and caller scratch.
    pub fn retained_bytes(&self) -> usize {
        self.constants.capacity() * size_of::<(u32, Goldilocks)>()
            + self.operations.capacity() * size_of::<Interpolation>()
            + self.roots.capacity() * size_of::<u32>()
    }

    pub fn operations_by_coordinate(&self) -> Vec<usize> {
        let mut counts = vec![0; self.log_rows as usize];
        for operation in &self.operations {
            counts[operation.coordinate as usize] += 1;
        }
        counts
    }

    /// Evaluate all columns. `point[0]` corresponds to the least-significant
    /// row bit, matching Hypercat's dense MLE evaluator. No divisions, hashing,
    /// or allocations occur here; Boolean coordinates are supported directly.
    pub fn evaluate(
        &self,
        point: &[GoldilocksQuadratic],
        scratch: &mut [GoldilocksQuadratic],
        output: &mut [GoldilocksQuadratic],
    ) -> Result<()> {
        if point.len() != self.log_rows as usize
            || scratch.len() != self.slots
            || output.len() != self.roots.len()
        {
            return Err("selector evaluation dimensions differ".into());
        }
        for &(id, value) in &self.constants {
            scratch[id as usize] = GoldilocksQuadratic::from_base(value);
        }
        for operation in &self.operations {
            let low = scratch[operation.low as usize];
            let high = scratch[operation.high as usize];
            scratch[operation.output as usize] =
                low + (high - low) * point[operation.coordinate as usize];
        }
        for (output, &root) in output.iter_mut().zip(&self.roots) {
            *output = scratch[root as usize];
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hypercat::Field;
    type F = Goldilocks;
    type E = GoldilocksQuadratic;

    fn check(columns: &[Vec<F>], point: &[E]) {
        let slices: Vec<_> = columns.iter().map(Vec::as_slice).collect();
        let program = PublicSelectorProgram::compile(&slices, 1 << 20).unwrap();
        let mut scratch = vec![E::ZERO; program.scratch_elements()];
        let mut output = vec![E::ZERO; columns.len()];
        program.evaluate(point, &mut scratch, &mut output).unwrap();
        // Independent equality-basis definition, rather than the DAG fold.
        for (column, actual) in columns.iter().zip(output) {
            let expected = column.iter().enumerate().fold(E::ZERO, |sum, (row, &v)| {
                let weight = point.iter().enumerate().fold(E::ONE, |w, (bit, &r)| {
                    w * if (row >> bit) & 1 == 0 { E::ONE - r } else { r }
                });
                sum + E::from_base(v) * weight
            });
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn selectors_match_independent_mle_and_boolean_rows() {
        for log_rows in 0..=8 {
            let n = 1 << log_rows;
            let columns = vec![
                (0..n)
                    .map(|i| F::from((i * i + 17 * i + 31) as u64))
                    .collect(),
                (0..n).map(|i| F::from((i % 3) as u64)).collect(),
                (0..n).map(|i| F::from(((i / 4) % 2) as u64)).collect(),
                vec![F::ONE; n],
                vec![F::ZERO; n],
            ];
            let point: Vec<_> = (0..log_rows)
                .map(|i| E::new(F::from((13 + i) as u64), F::from((27 + 3 * i) as u64)))
                .collect();
            check(&columns, &point);
            for row in 0..n.min(16) {
                let point: Vec<_> = (0..log_rows)
                    .map(|bit| E::from(((row >> bit) & 1) as u64))
                    .collect();
                check(&columns, &point);
            }
        }
    }

    #[test]
    fn selectors_share_subtrees_but_preserve_coordinate() {
        let a = vec![F::ZERO, F::ONE, F::ZERO, F::ONE];
        let b = vec![F::ZERO, F::ZERO, F::ONE, F::ONE];
        let program = PublicSelectorProgram::compile(&[&a, &b, &a], 4).unwrap();
        assert_eq!(program.constant_count(), 2);
        assert_eq!(program.operation_count(), 2);
        assert_eq!(program.operations_by_coordinate(), vec![1, 1]);
        check(&[a.clone(), b, a], &[E::from(3), E::from(5)]);
    }

    #[test]
    fn selectors_validate_shapes_and_complexity_budget() {
        assert!(PublicSelectorProgram::compile(&[], 10).is_err());
        assert!(PublicSelectorProgram::compile(&[&[]], 10).is_err());
        assert!(PublicSelectorProgram::compile(&[&[F::ZERO; 3]], 10).is_err());
        assert!(PublicSelectorProgram::compile(&[&[F::ZERO; 2], &[F::ZERO; 4]], 10).is_err());
        assert!(PublicSelectorProgram::compile(&[&[F::ZERO, F::ONE]], 2).is_err());
        let program = PublicSelectorProgram::compile(&[&[F::ZERO, F::ONE]], 3).unwrap();
        assert!(
            program
                .evaluate(&[], &mut [E::ZERO; 3], &mut [E::ZERO])
                .is_err()
        );
        assert!(
            program
                .evaluate(&[E::ZERO], &mut [E::ZERO; 2], &mut [E::ZERO])
                .is_err()
        );
        assert!(
            program
                .evaluate(&[E::ZERO], &mut [E::ZERO; 3], &mut [])
                .is_err()
        );
    }
}
