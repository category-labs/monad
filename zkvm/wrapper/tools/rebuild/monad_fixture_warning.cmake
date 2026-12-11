# External build-only adaptation recorded by PHASE1_STATUS.md. The pinned
# source is unchanged. Demote unused L1 helper diagnostics in this file only.
function(monad_fixture_demote_unused_l1_helpers)
  if(NOT TARGET monad-zkvm-guest)
    message(FATAL_ERROR "expected monad-zkvm-guest target was not configured")
  endif()
  get_target_property(_fixture_guest_source monad-zkvm-guest SOURCE_DIR)
  set_property(SOURCE "${_fixture_guest_source}/execute_witness.cpp"
    DIRECTORY "${_fixture_guest_source}"
    APPEND PROPERTY COMPILE_OPTIONS "-Wno-error=unused-function")
endfunction()
cmake_language(DEFER CALL monad_fixture_demote_unused_l1_helpers)
