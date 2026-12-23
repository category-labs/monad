# Copyright (C) 2025 Category Labs, Inc.
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <http://www.gnu.org/licenses/>.

set(osaka_excluded_tests
    # Unimplemented Prague EIPs
    "BlockchainTests.for_*/prague/eip6110_deposits/*"
    "BlockchainTests.for_*/prague/eip7685_general_purpose_el_requests/*"

    # New features in Osaka
    "BlockchainTests.for_*/osaka/eip7594_peerdas/*"
    "BlockchainTests.for_*/osaka/eip7934_block_rlp_limit/*"
    "BlockchainTests.for_*/osaka/eip7825_transaction_gas_limit_cap/*"

    # Stricter validation of base fee
    "BlockchainTests.for_*/london/validation/header/invalid_header.json"
)
