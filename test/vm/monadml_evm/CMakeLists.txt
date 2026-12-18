# Copyright (C) 2025-26 Category Labs, Inc.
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

find_program(OPAM opam REQUIRED)

execute_process(
    COMMAND ${OPAM} exec --switch=monad-spec -- which dune
    OUTPUT_VARIABLE DUNE
    OUTPUT_STRIP_TRAILING_WHITESPACE
    RESULT_VARIABLE DUNE_RESULT
)

if(NOT DUNE_RESULT EQUAL 0)
    message(FATAL_ERROR "unable to find dune in the monad-spec opam switch; run scripts/ubuntu-build/install-ocaml.sh")
endif()

set(LIBMONADML_WORKING_DIR "${CMAKE_SOURCE_DIR}/third_party/monad-execution-specs")
if(NOT EXISTS "${LIBMONADML_WORKING_DIR}/dune-project" OR NOT EXISTS "${LIBMONADML_WORKING_DIR}/third_party/evmc/include")
    message(FATAL_ERROR "third_party/monad-execution-specs is not checked out; run: git submodule update --init --checkout third_party/monad-execution-specs && git -C third_party/monad-execution-specs submodule update --init third_party/evmc")
endif()
set(LIBMONADML_BUILD_DIR "${LIBMONADML_WORKING_DIR}/_build")
set(LIBMONADML_EVM "${LIBMONADML_BUILD_DIR}/default/bindings/vm/libmonadml_evm.so")

add_custom_target(build-monadml-evm ALL
    COMMAND ${OPAM} exec --switch=monad-spec -- ${DUNE} build bindings/vm/libmonadml_evm.so --profile release --pkg=disabled
    WORKING_DIRECTORY "${LIBMONADML_WORKING_DIR}"
    BYPRODUCTS "${LIBMONADML_EVM}"
    COMMENT "Building OCaml VM reference implementation with ${DUNE}"
    VERBATIM
)

set_property(
    DIRECTORY
    APPEND
    PROPERTY ADDITIONAL_CLEAN_FILES
    "${LIBMONADML_BUILD_DIR}"
)

add_library(monadml-evm SHARED IMPORTED GLOBAL)

set_target_properties(monadml-evm PROPERTIES
  IMPORTED_LOCATION "${LIBMONADML_EVM}"
  INTERFACE_INCLUDE_DIRECTORIES "${CMAKE_CURRENT_SOURCE_DIR}/.."
)

add_dependencies(monadml-evm build-monadml-evm)
