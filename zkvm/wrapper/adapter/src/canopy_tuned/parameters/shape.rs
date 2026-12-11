use super::*;
pub(super) struct RsShape;

pub(super) struct CosetShape {
    dimension: usize,
    length: usize,
    shift: Goldilocks,
    generator: Goldilocks,
}

impl<F: ExtensionField<Goldilocks>> ReedSolomonKernel<Goldilocks, F> for RsShape {
    type Prepared = CosetShape;

    fn prepare(
        log_dimension: u32,
        log_blowup: u32,
        shift: Goldilocks,
    ) -> std::result::Result<Self::Prepared, Error> {
        let log_length = log_dimension
            .checked_add(log_blowup)
            .ok_or(Error::InvalidParameter)?;
        if shift.is_zero() || log_length > 32 {
            return Err(Error::InvalidParameter);
        }
        let dimension = 1_usize
            .checked_shl(log_dimension)
            .ok_or(Error::InvalidParameter)?;
        let length = 1_usize
            .checked_shl(log_length)
            .ok_or(Error::InvalidParameter)?;
        let generator =
            Goldilocks::primitive_root_of_unity(log_length).ok_or(Error::InvalidParameter)?;
        Ok(CosetShape {
            dimension,
            length,
            shift,
            generator,
        })
    }

    fn dimension(prepared: &Self::Prepared) -> usize {
        prepared.dimension
    }

    fn block_length(prepared: &Self::Prepared) -> usize {
        prepared.length
    }

    fn evaluation_point(prepared: &Self::Prepared, index: usize) -> Option<Goldilocks> {
        (index < prepared.length).then(|| prepared.shift * prepared.generator.pow(&[index as u64]))
    }

    fn encode(
        _: &Self::Prepared,
        _: UnivariateCoefficients<'_, F>,
        _: &mut [F],
    ) -> std::result::Result<(), Error> {
        Err(Error::InvalidParameter)
    }

    fn encode_bit_reversed(
        _: &Self::Prepared,
        _: UnivariateCoefficients<'_, F>,
        _: &mut [F],
    ) -> std::result::Result<(), Error> {
        Err(Error::InvalidParameter)
    }
}
