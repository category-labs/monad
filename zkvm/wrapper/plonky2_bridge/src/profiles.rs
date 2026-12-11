//! Stock Poseidon-stage PLONK repetitions for the native bridge.

use anyhow::{Error, bail};
use plonky2::{
    field::types::Field,
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{D, F};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum InnerRepetitions {
    #[default]
    Two,
    /// Experimental profile requiring a fresh registration of the chain.
    Three,
}

impl TryFrom<usize> for InnerRepetitions {
    type Error = Error;

    fn try_from(count: usize) -> Result<Self, Self::Error> {
        match count {
            2 => Ok(Self::Two),
            3 => Ok(Self::Three),
            _ => bail!("inner repetitions must be 2 or 3"),
        }
    }
}

impl InnerRepetitions {
    pub const fn count(self) -> usize {
        match self {
            Self::Two => 2,
            Self::Three => 3,
        }
    }

    pub const fn domain_separator_tag(self) -> Option<&'static str> {
        match self {
            Self::Two => None,
            Self::Three => Some("monad-zisk-inner-plonk3-v1"),
        }
    }

    pub(crate) fn leaf_config(self) -> CircuitConfig {
        CircuitConfig {
            num_challenges: self.count(),
            ..CircuitConfig::standard_recursion_zk_config()
        }
    }

    pub fn standard_config(self) -> CircuitConfig {
        CircuitConfig {
            num_challenges: self.count(),
            ..CircuitConfig::standard_recursion_config()
        }
    }
}

/// Bind the experimental PLONK repetition count and stage to the circuit
/// digest used by the Fiat–Shamir transcript. Each byte occupies one field
/// element, with the stage's byte length preceding its UTF-8 bytes.
pub(crate) fn bind_inner_stage_domain(builder: &mut CircuitBuilder<F, D>, stage: &str) {
    let Some(tag) = InnerRepetitions::try_from(builder.config.num_challenges)
        .ok()
        .and_then(InnerRepetitions::domain_separator_tag)
    else {
        return;
    };
    let mut separator = Vec::with_capacity(tag.len() + stage.len() + 2);
    separator.extend(tag.bytes().map(F::from_canonical_u8));
    separator.push(F::from_canonical_usize(stage.len()));
    separator.extend(stage.bytes().map(F::from_canonical_u8));
    separator.push(F::from_canonical_usize(builder.config.num_challenges));
    builder.set_domain_separator(separator);
}
