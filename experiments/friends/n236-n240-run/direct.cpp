// Independent N240 check. Compile without NDEBUG, link with GMP.
#include <array>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <limits>

#ifdef NDEBUG
#error Enable assertions for the audit
#endif

int main() {
    constexpr uint64_t limit = 7216102492ULL;
    constexpr unsigned cap = 480;
    // For r odd inputs, 3^r < 2^j iff j >= bitlength(3^r).
    std::array<unsigned, cap+1> drop_at{};
    mpz_class power = 1;
    for (auto &d : drop_at) {
        d = mpz_sizeinbase(power.get_mpz_t(), 2);
        power *= 3;
    }
    std::array<uint64_t, cap+1> histogram{};
    unsigned record = 0;
    uint64_t witness = 0, peak = 0, steps = 0;
    for (uint64_t x = 2; x <= limit; ++x) {
        uint64_t y = x;
        unsigned r = 0;
        for (unsigned j = 1; ; ++j) {
            assert(j <= cap);
            if (y & 1) {
                ++r;
                assert(y <= (std::numeric_limits<uint64_t>::max()-1)/3);
                y = (3*y+1)/2;
            } else {
                y /= 2;
            }
            if (y > peak) peak = y;
            bool pure = j >= drop_at[r], actual = y < x;
            if (pure != actual) {
                std::cerr << "Mismatch x j y r " << x << ' ' << j << ' ' << y << ' ' << r << '\n';
                return 1;
            }
            if (actual) {
                ++histogram[j];
                steps += j;
                if (j > record) { record = j; witness = x; }
                break;
            }
        }
    }
    uint64_t total = 0;
    for (unsigned j = 1; j <= cap; ++j) {
        total += histogram[j];
        if (histogram[j]) std::cout << j << ' ' << histogram[j] << '\n';
    }
    assert(total == limit-1);
    std::cout << "starts " << total << " steps " << steps << " max " << record
              << " first " << witness << " ties " << histogram[record] << " peak " << peak << '\n';
}
