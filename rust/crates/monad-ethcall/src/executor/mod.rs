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

use std::{
    ffi::{CStr, CString},
    num::NonZeroU64,
    path::Path,
    ptr::NonNull,
};

use tracing::info;

pub use self::{
    call::{EthCallError, EthCallRequest, EthCallSuccess},
    simulate::{EthSimulateError, EthSimulateSuccess},
    trace::{EthTraceError, EthTraceSuccess},
};
use crate::ffi;

mod call;
mod simulate;
mod trace;

pub(super) const ETH_CALL_SUCCESS: i32 = 0;
pub(super) const EVMC_OUT_OF_GAS: i32 = 3;
pub(super) const EVMC_MONAD_RESERVE_BALANCE_VIOLATION: i32 = 18;

#[derive(Clone, Debug)]
pub struct NullPointerError;

#[derive(Clone, Debug)]
pub enum MessageError {
    NullPointerError,
    InvalidUtf8Error,
}

#[derive(Debug)]
pub struct MonadExecutor {
    eth_call_executor: *mut ffi::monad_executor,
}

unsafe impl Send for MonadExecutor {}
unsafe impl Sync for MonadExecutor {}

impl MonadExecutor {
    pub fn new(
        short_tx_pool_config: ffi::PoolConfig,
        long_tx_pool_config: ffi::PoolConfig,
        block_pool_config: ffi::PoolConfig,
        tx_exec_num_fibers: u32,
        node_lru_max_mem: u64,
        triedb_path: &Path,
    ) -> Self {
        Self::new_with_db_path(
            short_tx_pool_config,
            long_tx_pool_config,
            block_pool_config,
            tx_exec_num_fibers,
            node_lru_max_mem,
            Some(triedb_path),
        )
    }

    pub fn new_null_db(
        short_tx_pool_config: ffi::PoolConfig,
        long_tx_pool_config: ffi::PoolConfig,
        block_pool_config: ffi::PoolConfig,
        tx_exec_num_fibers: u32,
        node_lru_max_mem: u64,
    ) -> Self {
        Self::new_with_db_path(
            short_tx_pool_config,
            long_tx_pool_config,
            block_pool_config,
            tx_exec_num_fibers,
            node_lru_max_mem,
            None,
        )
    }

    /// The executor of the private domain `domain_chain_id`, whose triedb is at `triedb_path`.
    /// It executes calls under the domain's rules.
    pub fn new_private_domain(
        short_tx_pool_config: ffi::PoolConfig,
        long_tx_pool_config: ffi::PoolConfig,
        block_pool_config: ffi::PoolConfig,
        tx_exec_num_fibers: u32,
        node_lru_max_mem: u64,
        triedb_path: &Path,
        domain_chain_id: NonZeroU64,
    ) -> Self {
        Self::create(
            short_tx_pool_config,
            long_tx_pool_config,
            block_pool_config,
            tx_exec_num_fibers,
            node_lru_max_mem,
            Some(triedb_path),
            Some(domain_chain_id),
        )
    }

    pub fn new_with_db_path(
        short_tx_pool_config: ffi::PoolConfig,
        long_tx_pool_config: ffi::PoolConfig,
        block_pool_config: ffi::PoolConfig,
        tx_exec_num_fibers: u32,
        node_lru_max_mem: u64,
        triedb_path: Option<&Path>,
    ) -> Self {
        Self::create(
            short_tx_pool_config,
            long_tx_pool_config,
            block_pool_config,
            tx_exec_num_fibers,
            node_lru_max_mem,
            triedb_path,
            None,
        )
    }

    fn create(
        short_tx_pool_config: ffi::PoolConfig,
        long_tx_pool_config: ffi::PoolConfig,
        block_pool_config: ffi::PoolConfig,
        tx_exec_num_fibers: u32,
        node_lru_max_mem: u64,
        triedb_path: Option<&Path>,
        domain_chain_id: Option<NonZeroU64>,
    ) -> Self {
        monad_cxx::init_cxx_logging(tracing::Level::WARN);

        let dbpath = triedb_path.map(|path| {
            CString::new(path.to_str().expect("invalid path")).expect("failed to create CString")
        });

        let eth_call_executor = unsafe {
            ffi::monad_executor_create(
                short_tx_pool_config,
                long_tx_pool_config,
                block_pool_config,
                tx_exec_num_fibers,
                node_lru_max_mem,
                dbpath
                    .as_ref()
                    .map_or(std::ptr::null(), |path| path.as_c_str().as_ptr()),
                // Zero means the L1.
                domain_chain_id.map_or(0, NonZeroU64::get),
            )
        };

        Self { eth_call_executor }
    }
}

impl Drop for MonadExecutor {
    fn drop(&mut self) {
        info!("dropping eth_call_executor");
        unsafe {
            ffi::monad_executor_destroy(self.eth_call_executor);
        }
        info!("eth_call_executor successfully destroyed");
    }
}

pub(crate) struct MonadExecutorResult {
    inner: NonNull<ffi::monad_executor_result>,
}

impl MonadExecutorResult {
    pub fn from_c_handle(c_handle: *mut ffi::monad_executor_result) -> Option<Self> {
        NonNull::new(c_handle).map(|inner| Self { inner })
    }

    pub fn status_code(&self) -> i32 {
        unsafe { self.inner.as_ref() }.status_code
    }

    pub fn encoded_trace(&self) -> Result<Box<[u8]>, NullPointerError> {
        let this = unsafe { self.inner.as_ref() };

        unsafe { byte_vec_from_raw_parts(this.encoded_trace, this.encoded_trace_len) }
    }

    pub fn output_data(&self) -> Result<Box<[u8]>, NullPointerError> {
        let this = unsafe { self.inner.as_ref() };

        unsafe { byte_vec_from_raw_parts(this.output_data, this.output_data_len) }
    }

    pub fn message(&self) -> Result<String, MessageError> {
        let this = unsafe { self.inner.as_ref() };
        if this.message.is_null() {
            return Err(MessageError::NullPointerError);
        }

        let cstr_msg = unsafe { CStr::from_ptr(this.message.cast()) }
            .to_str()
            .map_err(|_| MessageError::InvalidUtf8Error)?;

        Ok(String::from(cstr_msg))
    }

    pub fn gas_used(&self) -> u64 {
        unsafe { self.inner.as_ref() }.gas_used as u64
    }

    pub fn gas_refund(&self) -> u64 {
        unsafe { self.inner.as_ref() }.gas_refund as u64
    }
}

impl Drop for MonadExecutorResult {
    fn drop(&mut self) {
        unsafe {
            ffi::monad_executor_result_release(self.inner.as_ptr());
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum EthCallResult {
    Success,
    OutOfGas,
    ExecutionError,
    ReserveBalanceViolation,
    #[default]
    OtherError,
}

pub fn decode_revert_message(output_data: &[u8]) -> Option<String> {
    // https://docs.soliditylang.org/en/latest/control-structures.html#revert
    alloy_sol_types::decode_revert_reason(output_data).and_then(|message| {
        let parsed_message = message
            .strip_prefix("revert: ")
            .or_else(|| message.strip_prefix("panic: "))
            .unwrap_or(&message)
            .trim();
        if parsed_message.is_empty() {
            None
        } else {
            Some(parsed_message.to_string())
        }
    })
}

unsafe fn byte_vec_from_raw_parts(
    data: *mut u8,
    len: usize,
) -> Result<Box<[u8]>, NullPointerError> {
    if len == 0 {
        return Ok(Box::new([]));
    }

    if data.is_null() {
        return Err(NullPointerError);
    }

    Ok(Box::from(std::slice::from_raw_parts(data, len)))
}

#[cfg(test)]
mod tests {
    use alloy_primitives::hex;

    use super::*;

    #[test]
    fn test_decode_revert_message() {
        // https://github.com/ethereum/execution-apis/blob/37c2b9e/tests/eth_call/call-revert-abi-error.io
        let data = hex::decode(
            "0x08c379a00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000a75736572206572726f72"
        ).unwrap();
        let message = decode_revert_message(&data).unwrap();
        assert_eq!(message, String::from("user error"));

        // https://github.com/ethereum/execution-apis/blob/37c2b9e/tests/eth_call/call-revert-abi-panic.io
        let data = hex::decode(
            "0x4e487b710000000000000000000000000000000000000000000000000000000000000001",
        )
        .unwrap();
        let message = decode_revert_message(&data).unwrap();
        assert_eq!(message, String::from("assertion failed (0x01)"));
    }
}
