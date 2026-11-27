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

#include <category/execution/ethereum/precompiles.hpp>
#include <category/vm/evm/explicit_traits.hpp>

MONAD_NAMESPACE_BEGIN

template <Traits traits>
bool is_domain_precompile(Address const &address)
{
    return is_eth_precompile<traits>(address);
}

EXPLICIT_MONAD_TRAITS(is_domain_precompile);

template <Traits traits>
std::optional<vm::Result> check_call_domain_precompile(
    State &, CallTracerBase &, vm::Message const &, bool, uint64_t,
    ChainContext<traits> const *, vm::TxContext const *, Transaction const *)
{
    // The guest executes public blocks and has no private-domain crypto.
    return vm::Result{CallStatus::Rejected};
}

EXPLICIT_MONAD_TRAITS(check_call_domain_precompile);

MONAD_NAMESPACE_END
