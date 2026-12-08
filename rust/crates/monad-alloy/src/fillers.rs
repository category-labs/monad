// Copyright (C) 2025-26 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

use alloy_provider::{
    fillers::{
        ChainIdFiller, FillerControlFlow, GasFillable, GasFiller, JoinFill, NonceFiller,
        RecommendedFillers, TxFiller,
    },
    utils::{Eip1559Estimation, Eip1559Estimator},
    Provider, SendableTx,
};
use alloy_transport::{TransportError, TransportResult};

use crate::{MonadNetwork, MonadTransactionRequest};

/// Native requests retain explicit fee caps and never fall back to legacy fees.
#[derive(Clone, Debug, Default)]
pub struct MonadGasFiller {
    ethereum: GasFiller,
}

impl MonadGasFiller {
    /// Use the supplied estimator for dynamic-fee requests.
    pub fn new(estimator: Eip1559Estimator) -> Self {
        let mut ethereum = GasFiller::default();
        ethereum.estimator = estimator;
        Self { ethereum }
    }
}

pub type MonadFillers = JoinFill<MonadGasFiller, JoinFill<NonceFiller, ChainIdFiller>>;

impl RecommendedFillers for MonadNetwork {
    type RecommendedFillers = MonadFillers;
    fn recommended_fillers() -> Self::RecommendedFillers {
        Default::default()
    }
}

impl TxFiller<MonadNetwork> for MonadGasFiller {
    type Fillable = GasFillable;

    fn status(&self, tx: &MonadTransactionRequest) -> FillerControlFlow {
        if tx.validate().is_err() {
            return FillerControlFlow::Ready;
        }
        if !tx.is_native() {
            return <GasFiller as TxFiller<MonadNetwork>>::status(&self.ethereum, tx);
        }
        if tx.inner.gas.is_some()
            && tx.inner.max_fee_per_gas.is_some()
            && tx.inner.max_priority_fee_per_gas.is_some()
        {
            FillerControlFlow::Finished
        } else {
            FillerControlFlow::Ready
        }
    }
    fn fill_sync(&self, _tx: &mut SendableTx<MonadNetwork>) {}

    async fn prepare<P: Provider<MonadNetwork>>(
        &self,
        provider: &P,
        tx: &MonadTransactionRequest,
    ) -> TransportResult<Self::Fillable> {
        tx.validate().map_err(TransportError::local_usage_str)?;
        let gas_limit = async {
            match tx.inner.gas {
                Some(gas) => Ok(gas),
                None => provider.estimate_gas(tx.clone()).await,
            }
        };
        match tx.inner.transaction_type {
            None => return self.ethereum.prepare(provider, tx).await,
            Some(0 | 1) => {
                let gas_price = async {
                    match tx.inner.gas_price {
                        Some(price) => Ok(price),
                        None => provider.get_gas_price().await,
                    }
                };
                let (gas_limit, gas_price) =
                    futures::future::try_join(gas_limit, gas_price).await?;
                return Ok(GasFillable::Legacy {
                    gas_limit,
                    gas_price,
                });
            }
            _ => {}
        }
        let fees = async {
            let (cap, tip) = (tx.inner.max_fee_per_gas, tx.inner.max_priority_fee_per_gas);
            if let (Some(max_fee_per_gas), Some(max_priority_fee_per_gas)) = (cap, tip) {
                return Ok(Eip1559Estimation {
                    max_fee_per_gas,
                    max_priority_fee_per_gas,
                });
            }
            let mut estimate = provider
                .estimate_eip1559_fees_with(self.ethereum.estimator.clone())
                .await?;
            if let Some(cap) = cap {
                estimate.max_fee_per_gas = cap;
                estimate.max_priority_fee_per_gas = estimate.max_priority_fee_per_gas.min(cap);
            } else if let Some(tip) = tip {
                // Preserve the estimator's base-fee allowance when raising the tip.
                let extra_tip = tip.saturating_sub(estimate.max_priority_fee_per_gas);
                estimate.max_fee_per_gas = estimate.max_fee_per_gas.saturating_add(extra_tip);
                estimate.max_priority_fee_per_gas = tip;
            }
            Ok(estimate)
        };
        let (gas_limit, estimate) = futures::future::try_join(gas_limit, fees).await?;
        if estimate.max_priority_fee_per_gas > estimate.max_fee_per_gas {
            return Err(TransportError::local_usage_str(
                "filled maxPriorityFeePerGas exceeds maxFeePerGas",
            ));
        }
        Ok(GasFillable::Eip1559 {
            gas_limit,
            estimate,
        })
    }

    async fn fill(
        &self,
        fillable: Self::Fillable,
        tx: SendableTx<MonadNetwork>,
    ) -> TransportResult<SendableTx<MonadNetwork>> {
        self.ethereum.fill(fillable, tx).await
    }
}
