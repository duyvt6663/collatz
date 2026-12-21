// Generate then independently verify a finite inequality for every unit
// modulo 3^15. Only the direct verification is used in the proof.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int m = 4782969;       // 3^14
constexpr int period = 2*m/3;   // size of (Z/mZ)^*
constexpr int full = 3*m;
constexpr int cap = 67;
using Vec = std::vector<int>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid inverse cost certificate");
}

// One scan in exponent order computes candidate costs for all states.
// A period of powers of 2 modulo 3m contains three copies modulo m.
Vec generate() {
    Vec child(3*period, -1), residue(period), best(period), price(m);
    int z = 1;
    for (int j = 0; j < 3*period; ++j) {
        if (j < period) residue[j] = z % m;
        if (z % 9 == 4 || z % 9 == 7) child[j] = z/3;
        z = (2*z) % full;
    }
    require(z == 1);
    for (int step = 1; step <= 310; ++step) {
        std::fill(best.begin(),best.end(),0);
        int next = 100000;
        // Next eligible exponents after the end of the cycle.
        for (int j = 0; j < 16; ++j) {
            if (child[j] >= 0) next = std::min(next,8*j+price[child[j]]);
        }
        for (int block = 2; block >= 0; --block) {
            for (int j = period-1; j >= 0; --j) {
                next += 8;
                best[j] = std::max(best[j],next-17);
                const int c = child[block*period+j];
                if (c >= 0) next = std::min(next,price[c]);
            }
        }
        bool changed = false;
        for (int j = 0; j < period; ++j) {
            int &p = price[residue[j]];
            if (best[j] > p) {
                p = best[j];
                changed = true;
            }
        }
        if (!changed) {
            std::cout << "Candidate stabilized at sweep " << step << '\n';
            return price;
        }
    }
    throw std::runtime_error("candidate generation exceeded sweep budget");
}

// This step does not assume any period, convergence, or correctness of
// generate(). For each z we try d = 1,...,10 using the actual inverse.
void verify(const Vec& price) {
    require(price.size() == m);
    for (int v : price) require(0 <= v && v <= cap);
    std::uint64_t count = 0;
    int largest = 0;
    for (int z = 1; z < full; ++z) {
        if (z % 3 == 0) continue;
        bool found = false;
        for (int d = 1; d <= 10; ++d) {
            const std::int64_t v = (std::int64_t{z} << d) - 1;
            if (v % 3 != 0 || v % 9 == 0) continue;
            const int child = static_cast<int>((v/3) % m);
            if (8*d + price[child] <= 17 + price[z % m]) {
                largest = std::max(largest,d);
                found = true;
                break;
            }
        }
        require(found);
        ++count;
    }
    require(count == 9565938);
    std::cout << count << " unit classes verified, largest d " << largest
              << ", maximum potential " << *std::max_element(price.begin(),price.end()) << '\n';
}
}

int main() {
    verify(generate());
}
