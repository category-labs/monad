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

use alloy_eips::eip2718::{Decodable2718, Eip2718Result};
use alloy_rlp::Header;

use crate::{native::finish, MONAD_TX_TYPE};

/// Native block and IPC items have their own bounded RLP string. Ethereum
/// items retain the network decoding rules of the corresponding Alloy envelope.
pub(crate) fn network_decode<T, E>(buf: &mut &[u8]) -> Eip2718Result<T>
where
    T: Decodable2718 + From<E>,
    E: Decodable2718,
{
    let mut contents = *buf;
    let header = Header::decode(&mut contents)?;
    if header.list || header.payload_length == 0 || contents.first() != Some(&MONAD_TX_TYPE) {
        return E::network_decode(buf).map(Into::into);
    }

    let (payload, rest) = contents.split_at(header.payload_length);
    let mut body = &payload[1..];
    let native = T::typed_decode(MONAD_TX_TYPE, &mut body)?;
    finish(body)?;
    *buf = rest;
    Ok(native)
}
