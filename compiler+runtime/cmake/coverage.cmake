if(CMAKE_BUILD_TYPE STREQUAL "coverage" OR cljn_coverage)
  list(APPEND cljn_aot_compiler_flags -fprofile-instr-generate -fcoverage-mapping)
  list(APPEND cljn_linker_flags -fprofile-instr-generate -fcoverage-mapping)
endif()
