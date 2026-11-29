// cert_check.hpp: explicit certificate checks shared by the C++ provers.
//
// Unlike assert(), CERT_CHECK is never compiled out (it ignores NDEBUG). On
// failure it prints the failed condition and location and terminates the whole
// process with exit status 1, also when called inside an OpenMP region.
#pragma once
#include <cstdio>
#include <cstdlib>

[[noreturn]] inline void cert_check_fail(const char* cond, const char* file, int line) {
    std::fprintf(stderr, "CERTIFICATE CHECK FAILED: %s (%s:%d)\n", cond, file, line);
    std::fflush(stderr);
    std::fflush(stdout);
    std::exit(1);
}

#define CERT_CHECK(cond) \
    do { if (!(cond)) cert_check_fail(#cond, __FILE__, __LINE__); } while (0)
