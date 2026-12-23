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

set(prague_excluded_tests
    # Long-running tests
    "BlockchainTests.for_*/prague/eip2935_historical_block_hashes_from_state/block_hashes/block_hashes_history.json"

    # Stricter validation of base fee
    "BlockchainTests.for_*/london/validation/header/invalid_header.json"
)
