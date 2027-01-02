// Integer computation of the terminal score B = odds minus evens.
// Build with a C++17 compiler. Requires about 64 MiB at 26 bits.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#ifdef NDEBUG
#error "Compile with assertions enabled."
#endif

#ifndef BLOCK
#define BLOCK 14
#endif
#ifndef TABLE_BITS
#define TABLE_BITS 26
#endif
static_assert(BLOCK >= 10 && BLOCK <= 14 && TABLE_BITS >= 16 && TABLE_BITS <= 26);
int main() {
    constexpr uint32_t end = 1u << TABLE_BITS;
    std::vector<int16_t> score(end / 2, 0);
    uint32_t lo = 1, hi = 1;
    int low = 0, high = 0, longest = 0;
    uint64_t largest = 1;
    for (uint32_t p = 3; p < end; p += 2) {
        uint64_t x = p;
        int delta = 0, duration = 0;
        do {
            assert(++duration <= 10000);
            if (x & 1) {
                assert(x <= (std::numeric_limits<uint64_t>::max() - 1) / 3);
                x = (3*x + 1) / 2;
                ++delta;
                largest = std::max(largest, x);
            } else {
                x /= 2;
                --delta;
            }
        } while (x >= p || !(x & 1));
        assert(x > 0 && x < p && (x & 1));
        int b = delta + score[x / 2];
        assert(-32768 <= b && b < 32768);
        score[p / 2] = static_cast<int16_t>(b);
        longest = std::max(longest, duration);
        if (b < low) { low = b; lo = p; }
        if (b > high) { high = b; hi = p; }
        if (p >= 31 && ((p+1) & p) == 0)
            std::cout << p+1 << " " << lo << " " << low << " " << hi << " " << high << "\n";
    }
    std::cout << "largest state " << largest << ", longest segment " << longest << "\n";
    // Extend the interval until the first score above 122 or the stop cap.
    // A k-bit residue i has the same first k parities as i + 2^k q.
    // The latter image increases by 3^a q for the tabulated rank a.
    constexpr unsigned k = BLOCK;
    struct Block { uint64_t gain, rem; int delta; };
    std::vector<Block> blocks(1u << k);
    for (uint32_t i = 0; i < blocks.size(); ++i) {
        uint64_t z = i, gain = 1;
        int delta = 0;
        for (unsigned j = 0; j < k; ++j) {
            if (z & 1) {
                z = (3*z + 1) / 2;
                gain *= 3;
                ++delta;
            } else {
                z /= 2;
                --delta;
            }
        }
        blocks[i] = {gain, z, delta};
    }
    for (uint64_t p = end + 1; p < (1ull << 31); p += 2) {
        uint64_t x = p;
        int delta = 0, chunks = 0;
        while (x >= end) {
            assert(++chunks < 10000);
            const auto& block = blocks[x & ((1u << k) - 1)];
            auto next = static_cast<__uint128_t>(x >> k)*block.gain + block.rem;
            assert(next > 0 && next <= std::numeric_limits<uint64_t>::max());
            x = static_cast<uint64_t>(next);
            delta += block.delta;
        }
        while (!(x & 1)) {
            x /= 2;
            --delta;
        }
        int b = score[x/2] + delta;
        if (b > 122) {
            std::cout << "boundary " << p << " " << b << " " << lo << " " << low << " " << hi << " " << high << "\n";
            return 0;
        }
        if (b < low) { low = b; lo = p; }
        if (b > high) { high = b; hi = p; }
    }
    std::cout << "cap reached " << lo << " " << low << "\n";
}
