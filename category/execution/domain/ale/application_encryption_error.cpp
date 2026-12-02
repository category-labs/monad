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

#include <category/execution/domain/ale/application_encryption_error.hpp>

#if __has_include(<boost/outcome/experimental/status-code/status-code/config.hpp>)
    #include <boost/outcome/experimental/status-code/status-code/generic_code.hpp>
#else
    #include <boost/outcome/experimental/status-code/generic_code.hpp>
#endif

#include <initializer_list>

BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE_BEGIN

std::initializer_list<quick_status_code_from_enum<
    monad::ApplicationEncryptionError>::mapping> const &
quick_status_code_from_enum<monad::ApplicationEncryptionError>::value_mappings()
{
    using monad::ApplicationEncryptionError;

    static std::initializer_list<mapping> const mappings = {
        {ApplicationEncryptionError::Success, "success", {errc::success}},
        {ApplicationEncryptionError::MethodNotSupported,
         "method not supported",
         {}},
        {ApplicationEncryptionError::ValueNonZero, "value is nonzero", {}},
        // The dispatcher returns this message as revert data. Unseal failures
        // must revert with no data.
        {ApplicationEncryptionError::UnsealFailed, "", {}},
        {ApplicationEncryptionError::SealFailed,
         "application encryption failed",
         {}},
        {ApplicationEncryptionError::SaltFailed, "salt generation failed", {}},
        {ApplicationEncryptionError::UnauthorizedCaller,
         "application encryption caller is not authorized",
         {}},
        {ApplicationEncryptionError::SpokeNotFound,
         "spoke account not found",
         {}},
        {ApplicationEncryptionError::DestinationKeyNotFound,
         "destination public key not found",
         {}},
    };

    return mappings;
}

BOOST_OUTCOME_SYSTEM_ERROR2_NAMESPACE_END
