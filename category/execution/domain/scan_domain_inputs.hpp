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

#pragma once

#include <category/core/address.hpp>
#include <category/core/result.hpp>
#include <category/execution/domain/config.hpp>
#include <category/execution/domain/inputs.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>

#include <cstdint>
#include <span>

MONAD_DOMAIN_NAMESPACE_BEGIN

// Checks the L1 header's logs bloom for the hub address and domain chain ID.
// If either is absent, the caller can skip reading receipts. A match can
// be a false positive.
bool may_have_domain_inputs(
    BlockHeader const &l1_header, Address const &domain_hub,
    uint64_t domain_chain_id);

// Collects inputs for domain_chain_id from the L1 header and DomainHub
// logs in receipt order. Rejects malformed events for this domain and
// ignores events for other domains.
Result<DomainInputs> scan_domain_inputs(
    BlockHeader const &l1_header, std::span<Receipt const>,
    Address const &domain_hub, uint64_t domain_chain_id);

MONAD_DOMAIN_NAMESPACE_END
