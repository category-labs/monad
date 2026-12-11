//! Bounded reader for the extended Goldilocks R1CS emitted by Circom.

use crate::gates::GateKind;
use hypercat::Goldilocks;
use std::{fmt, ops::Range};

/// Maximum encoded size supported by the Phase 2 importer.
pub const MAX_R1CS_BYTES: usize = 64 * 1024 * 1024;
const SECTION_COUNT: usize = 5;
const MAX_WIRES: u32 = 1_000_000;
const MAX_CONSTRAINTS: u32 = 1_000_000;
const MAX_TERMS: usize = 2_000_000;
const MAX_GATE_DEFINITIONS: usize = 256;
const MAX_GATE_APPLICATIONS: usize = 100_000;
const MAX_GATE_WIRES: usize = 4_000_000;
const MAX_GATE_NAME: usize = 64;
const MAX_GATE_PARAMETERS: usize = 32;
const TERM_BYTES: usize = 12;
const CONSTRAINT_LENGTH_BYTES: usize = 12;
const APPLICATION_HEADER_BYTES: usize = 8;

#[derive(Debug, Eq, PartialEq)]
pub struct ParseError {
    section: u32,
    offset: usize,
    reason: &'static str,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.section == 0 {
            write!(f, "R1CS file at byte {}: {}", self.offset, self.reason)
        } else {
            write!(
                f,
                "R1CS section {} at byte {}: {}",
                self.section, self.offset, self.reason
            )
        }
    }
}

impl std::error::Error for ParseError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Header {
    pub wire_count: u32,
    pub public_output_count: u32,
    pub public_input_count: u32,
    pub private_input_count: u32,
    pub label_count: u64,
    pub ordinary_constraint_count: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Term {
    pub wire: u32,
    pub coefficient: Goldilocks,
}

/// Enforces the product of the combinations A and B equal to C.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Constraint {
    pub a: Range<u32>,
    pub b: Range<u32>,
    pub c: Range<u32>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct GateDefinition {
    pub name: String,
    pub parameters: Vec<u64>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct GateApplication {
    pub definition: u32,
    pub wires: Range<u32>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct R1cs {
    pub header: Header,
    pub constraints: Vec<Constraint>,
    pub terms: Vec<Term>,
    pub wire_to_label: Vec<u64>,
    pub gate_definitions: Vec<GateDefinition>,
    pub gate_applications: Vec<GateApplication>,
    pub gate_wires: Vec<u32>,
}

impl R1cs {
    /// Parse all five sections and validate every field, wire, and gate.
    pub fn parse(bytes: &[u8]) -> Result<Self, ParseError> {
        let mut file = Reader::new(bytes, 0, 0);
        if bytes.len() > MAX_R1CS_BYTES {
            return Err(file.error("file exceeds the supported size"));
        }
        if file.take(4)? != b"r1cs" {
            return Err(file.error("invalid magic"));
        }
        if file.u32()? != 1 {
            return Err(file.error("unsupported version"));
        }
        if file.u32()? as usize != SECTION_COUNT {
            return Err(file.error("expected all five extended R1CS sections"));
        }

        let mut sections = [const { None }; SECTION_COUNT];
        for _ in 0..SECTION_COUNT {
            let id = file.u32()?;
            if !(1..=SECTION_COUNT as u32).contains(&id) {
                return Err(file.error("unknown section"));
            }
            let slot = &mut sections[id as usize - 1];
            if slot.is_some() {
                return Err(file.error("duplicate section"));
            }
            let length = usize::try_from(file.u64()?)
                .map_err(|_| file.error("section length exceeds the supported size"))?;
            let start = file.offset;
            *slot = Some(Reader::new(file.take(length)?, id, start));
        }
        file.finish()?;

        let [
            Some(header),
            Some(constraints),
            Some(labels),
            Some(definitions),
            Some(applications),
        ] = sections
        else {
            return Err(file.error("missing required section"));
        };
        let header = read_header(header)?;
        let (constraints, terms) = read_constraints(constraints, &header)?;
        let wire_to_label = read_wire_map(labels, &header)?;
        let (gate_definitions, gate_arities) = read_gate_definitions(definitions)?;
        let (gate_applications, gate_wires) =
            read_gate_applications(applications, &gate_arities, header.wire_count)?;
        Ok(Self {
            header,
            constraints,
            terms,
            wire_to_label,
            gate_definitions,
            gate_applications,
            gate_wires,
        })
    }

    /// Resolve a linear combination range emitted by this parser.
    pub fn combination(&self, range: &Range<u32>) -> &[Term] {
        &self.terms[range.start as usize..range.end as usize]
    }

    /// Resolve a gate application range emitted by this parser.
    pub fn application_wires(&self, application: &GateApplication) -> &[u32] {
        &self.gate_wires[application.wires.start as usize..application.wires.end as usize]
    }
}

struct Reader<'a> {
    rest: &'a [u8],
    section: u32,
    offset: usize,
}

impl<'a> Reader<'a> {
    fn new(rest: &'a [u8], section: u32, offset: usize) -> Self {
        Self {
            rest,
            section,
            offset,
        }
    }

    fn error(&self, reason: &'static str) -> ParseError {
        ParseError {
            section: self.section,
            offset: self.offset,
            reason,
        }
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8], ParseError> {
        let (head, tail) = self
            .rest
            .split_at_checked(count)
            .ok_or_else(|| self.error("read exceeds the section boundary"))?;
        self.rest = tail;
        self.offset += count;
        Ok(head)
    }

    fn u32(&mut self) -> Result<u32, ParseError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64, ParseError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn field_limb(&mut self) -> Result<u64, ParseError> {
        let value = self.u64()?;
        if value >= Goldilocks::MODULUS {
            return Err(self.error("noncanonical Goldilocks element"));
        }
        Ok(value)
    }

    fn finish(&self) -> Result<(), ParseError> {
        if !self.rest.is_empty() {
            return Err(self.error("trailing bytes"));
        }
        Ok(())
    }
}

fn read_header(mut section: Reader<'_>) -> Result<Header, ParseError> {
    if section.u32()? != 8 || section.u64()? != Goldilocks::MODULUS {
        return Err(section.error("expected the eight-byte Goldilocks field"));
    }
    let header = Header {
        wire_count: section.u32()?,
        public_output_count: section.u32()?,
        public_input_count: section.u32()?,
        private_input_count: section.u32()?,
        label_count: section.u64()?,
        ordinary_constraint_count: section.u32()?,
    };
    section.finish()?;
    if !(1..=MAX_WIRES).contains(&header.wire_count) {
        return Err(section.error("wire count exceeds the supported range"));
    }
    let input_output_count = 1
        + u64::from(header.public_output_count)
        + u64::from(header.public_input_count)
        + u64::from(header.private_input_count);
    if input_output_count > u64::from(header.wire_count) {
        return Err(section.error("input/output counts exceed the wire count"));
    }
    if header.label_count == 0 {
        return Err(section.error("empty label space"));
    }
    if header.ordinary_constraint_count > MAX_CONSTRAINTS {
        return Err(section.error("constraint count exceeds the supported range"));
    }
    Ok(header)
}

fn read_constraints(
    mut section: Reader<'_>,
    header: &Header,
) -> Result<(Vec<Constraint>, Vec<Term>), ParseError> {
    let count = header.ordinary_constraint_count as usize;
    let term_bytes = section
        .rest
        .len()
        .checked_sub(count * CONSTRAINT_LENGTH_BYTES)
        .ok_or_else(|| section.error("truncated constraint lengths"))?;
    let total_terms = term_bytes / TERM_BYTES;
    if term_bytes % TERM_BYTES != 0 || total_terms > MAX_TERMS {
        return Err(section.error("invalid constraint section size"));
    }
    let mut constraints = Vec::with_capacity(count);
    let mut terms = Vec::with_capacity(total_terms);
    for _ in 0..count {
        constraints.push(Constraint {
            a: read_combination(&mut section, header.wire_count, total_terms, &mut terms)?,
            b: read_combination(&mut section, header.wire_count, total_terms, &mut terms)?,
            c: read_combination(&mut section, header.wire_count, total_terms, &mut terms)?,
        });
    }
    section.finish()?;
    Ok((constraints, terms))
}

fn read_combination(
    section: &mut Reader<'_>,
    wire_count: u32,
    total_terms: usize,
    terms: &mut Vec<Term>,
) -> Result<Range<u32>, ParseError> {
    let count = section.u32()? as usize;
    let start = terms.len();
    if count > total_terms - start {
        return Err(section.error("linear combination exceeds the section term count"));
    }
    for _ in 0..count {
        let wire = section.u32()?;
        if wire >= wire_count {
            return Err(section.error("constraint wire is out of range"));
        }
        terms.push(Term {
            wire,
            coefficient: Goldilocks::from(section.field_limb()?),
        });
    }
    Ok(start as u32..terms.len() as u32)
}

fn read_wire_map(mut section: Reader<'_>, header: &Header) -> Result<Vec<u64>, ParseError> {
    let wire_count = header.wire_count as usize;
    if section.rest.len() != wire_count * 8 {
        return Err(section.error("wire-to-label map size does not match the wire count"));
    }
    let mut labels = Vec::with_capacity(wire_count);
    for _ in 0..wire_count {
        let label = section.u64()?;
        if label >= header.label_count {
            return Err(section.error("wire-to-label entry is out of range"));
        }
        labels.push(label);
    }
    Ok(labels)
}

fn read_gate_definitions(
    mut section: Reader<'_>,
) -> Result<(Vec<GateDefinition>, Vec<usize>), ParseError> {
    let count = section.u32()? as usize;
    if count > MAX_GATE_DEFINITIONS || count > section.rest.len() / 6 {
        return Err(section.error("invalid custom gate definition count"));
    }
    let mut definitions = Vec::with_capacity(count);
    let mut arities = Vec::with_capacity(count);
    for _ in 0..count {
        let prefix = &section.rest[..section.rest.len().min(MAX_GATE_NAME + 1)];
        let end = prefix
            .iter()
            .position(|&byte| byte == 0)
            .ok_or_else(|| section.error("missing or oversized custom gate name"))?;
        let bytes = section.take(end + 1)?;
        let name = std::str::from_utf8(&bytes[..end])
            .map_err(|_| section.error("invalid UTF-8 custom gate name"))?;
        let parameter_count = section.u32()? as usize;
        if parameter_count > MAX_GATE_PARAMETERS || parameter_count > section.rest.len() / 8 {
            return Err(section.error("invalid custom gate parameter count"));
        }
        let mut parameters = Vec::with_capacity(parameter_count);
        for _ in 0..parameter_count {
            parameters.push(section.field_limb()?);
        }
        let kind = GateKind::from_definition(name, &parameters)
            .map_err(|_| section.error("unsupported custom gate name or parameters"))?;
        definitions.push(GateDefinition {
            name: name.to_owned(),
            parameters,
        });
        arities.push(kind.arity());
    }
    section.finish()?;
    Ok((definitions, arities))
}

fn read_gate_applications(
    mut section: Reader<'_>,
    gate_arities: &[usize],
    wire_count: u32,
) -> Result<(Vec<GateApplication>, Vec<u32>), ParseError> {
    let count = section.u32()? as usize;
    if count > MAX_GATE_APPLICATIONS {
        return Err(section.error("custom gate application count exceeds the supported range"));
    }
    let wire_bytes = section
        .rest
        .len()
        .checked_sub(count * APPLICATION_HEADER_BYTES)
        .ok_or_else(|| section.error("truncated custom gate application headers"))?;
    let total_wires = wire_bytes / 8;
    if wire_bytes % 8 != 0 || total_wires > MAX_GATE_WIRES {
        return Err(section.error("invalid custom gate application section size"));
    }
    let mut applications = Vec::with_capacity(count);
    let mut wires = Vec::with_capacity(total_wires);
    for _ in 0..count {
        let definition = section.u32()?;
        let arity = section.u32()? as usize;
        let expected_arity = *gate_arities
            .get(definition as usize)
            .ok_or_else(|| section.error("application references an undefined custom gate"))?;
        if arity != expected_arity {
            return Err(
                section.error("custom gate application arity does not match the definition")
            );
        }
        let start = wires.len();
        if arity > total_wires - start {
            return Err(section.error("application exceeds the section wire count"));
        }
        for _ in 0..arity {
            let wire = section.u64()?;
            if wire >= u64::from(wire_count) {
                return Err(section.error("custom gate application wire is out of range"));
            }
            wires.push(wire as u32);
        }
        applications.push(GateApplication {
            definition,
            wires: start as u32..wires.len() as u32,
        });
    }
    section.finish()?;
    Ok((applications, wires))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u32_bytes(values: &[u32]) -> Vec<u8> {
        values
            .iter()
            .flat_map(|value| value.to_le_bytes())
            .collect()
    }

    fn fixture() -> [(u32, Vec<u8>); 5] {
        let mut header = 8u32.to_le_bytes().to_vec();
        header.extend(Goldilocks::MODULUS.to_le_bytes());
        header.extend(u32_bytes(&[10, 1, 0, 2]));
        header.extend(13u64.to_le_bytes());
        header.extend(1u32.to_le_bytes());

        let mut constraints = u32_bytes(&[1, 2]);
        constraints.extend(13u64.to_le_bytes());
        constraints.extend(u32_bytes(&[1, 3]));
        constraints.extend(17u64.to_le_bytes());
        constraints.extend(0u32.to_le_bytes());

        let labels = [0u64, 8, 1, 2, 3, 4, 5, 6, 7, 12]
            .iter()
            .flat_map(|label| label.to_le_bytes())
            .collect();

        let mut definition = 1u32.to_le_bytes().to_vec();
        definition.extend(b"CMul\0");
        definition.extend(0u32.to_le_bytes());
        let mut application = u32_bytes(&[1, 0, 9]);
        application.extend((1u64..10).flat_map(u64::to_le_bytes));

        [
            (2, constraints),
            (1, header),
            (3, labels),
            (4, definition),
            (5, application),
        ]
    }

    fn encode(sections: &[(u32, Vec<u8>)]) -> Vec<u8> {
        let mut data = b"r1cs".to_vec();
        data.extend(u32_bytes(&[1, sections.len() as u32]));
        for (id, payload) in sections {
            data.extend(id.to_le_bytes());
            data.extend((payload.len() as u64).to_le_bytes());
            data.extend(payload);
        }
        data
    }

    fn rejection(sections: &[(u32, Vec<u8>)], reason: &'static str) {
        let error = R1cs::parse(&encode(sections)).unwrap_err();
        assert_eq!(error.reason, reason, "{error}");
    }

    #[test]
    fn parses_all_sections_in_circom_order() {
        let r1cs = R1cs::parse(&encode(&fixture())).unwrap();
        let constraint = &r1cs.constraints[0];
        assert_eq!(r1cs.header.wire_count, 10);
        assert_eq!(r1cs.header.label_count, 13);
        assert_eq!(
            r1cs.combination(&constraint.a),
            &[Term {
                wire: 2,
                coefficient: Goldilocks::from(13u64)
            }]
        );
        assert_eq!(
            r1cs.combination(&constraint.b),
            &[Term {
                wire: 3,
                coefficient: Goldilocks::from(17u64)
            }]
        );
        assert!(r1cs.combination(&constraint.c).is_empty());
        assert_eq!(r1cs.wire_to_label, [0, 8, 1, 2, 3, 4, 5, 6, 7, 12]);
        assert_eq!(r1cs.gate_definitions[0].name, "CMul");
        assert!(r1cs.gate_definitions[0].parameters.is_empty());
        assert_eq!(
            r1cs.application_wires(&r1cs.gate_applications[0]),
            &[1, 2, 3, 4, 5, 6, 7, 8, 9]
        );
    }

    #[test]
    fn rejects_bad_section_tables_and_lengths() {
        let original = fixture();
        for truncated_at in 0..encode(&original).len() {
            assert!(R1cs::parse(&encode(&original)[..truncated_at]).is_err());
        }
        rejection(&original[..3], "expected all five extended R1CS sections");

        let mut sections = fixture();
        sections[0].0 = 1;
        rejection(&sections, "duplicate section");
        sections[0].0 = 6;
        rejection(&sections, "unknown section");

        let mut data = encode(&original);
        data[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(R1cs::parse(&data).is_err());
        let mut data = encode(&original);
        data.push(0);
        assert_eq!(R1cs::parse(&data).unwrap_err().reason, "trailing bytes");

        let mut sections = fixture();
        sections[0].1[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
        rejection(
            &sections,
            "linear combination exceeds the section term count",
        );
        sections[0].1.push(0);
        rejection(&sections, "invalid constraint section size");
    }

    #[test]
    fn rejects_noncanonical_terms_and_out_of_range_wires_or_labels() {
        let mut sections = fixture();
        sections[0].1[8..16].copy_from_slice(&Goldilocks::MODULUS.to_le_bytes());
        rejection(&sections, "noncanonical Goldilocks element");
        sections[0].1[4..8].copy_from_slice(&10u32.to_le_bytes());
        rejection(&sections, "constraint wire is out of range");

        let mut sections = fixture();
        sections[2].1[0..8].copy_from_slice(&13u64.to_le_bytes());
        rejection(&sections, "wire-to-label entry is out of range");

        let mut sections = fixture();
        sections[4].1[12..20].copy_from_slice(&10u64.to_le_bytes());
        rejection(&sections, "custom gate application wire is out of range");
    }

    #[test]
    fn rejects_unsupported_gate_definitions_and_applications() {
        let mut sections = fixture();
        sections[3].1[4] = b'X';
        rejection(&sections, "unsupported custom gate name or parameters");

        let mut sections = fixture();
        sections[3].1[9..13].copy_from_slice(&1u32.to_le_bytes());
        sections[3].1.extend(1u64.to_le_bytes());
        rejection(&sections, "unsupported custom gate name or parameters");
        sections[3].1[13..21].copy_from_slice(&Goldilocks::MODULUS.to_le_bytes());
        rejection(&sections, "noncanonical Goldilocks element");

        let mut sections = fixture();
        sections[4].1[4..8].copy_from_slice(&1u32.to_le_bytes());
        rejection(&sections, "application references an undefined custom gate");
        sections[4].1[4..8].copy_from_slice(&0u32.to_le_bytes());
        sections[4].1[8..12].copy_from_slice(&8u32.to_le_bytes());
        rejection(
            &sections,
            "custom gate application arity does not match the definition",
        );
    }
}
