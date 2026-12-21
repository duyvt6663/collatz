// Generate candidate weights by power iteration. Only verify() certifies them.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint32_t;
using L = std::uint64_t;
using Vec = std::vector<U>;
constexpr U scale = 1u << 30;
constexpr int J = 64;
using Coeffs = std::array<U, J + 1>;

// All supported m are powers of 3 below 2^24. The affine cycle v -> 4v+1
// enumerates child residues for successive j of fixed parity. The three
// lifts of a parent give three positions spaced m/3 apart in that cycle.
// This fast search is independent of the final integer inequality check.
Vec propose(int m, bool upper, int rounds, U ratio, const Coeffs& c) {
    int n = m / 3;
    Vec source(2*n);
    {
        Vec index(m);
        int v = 0;
        for (int i = 0; i < m; ++i) {
            index[v] = i;
            v = (4*v+1) % m;
        }
        for (int i = 0; i < n; ++i) {
            int a = (3*v+1) % m;
            for (int p = 0; p < 2; ++p) {
                a = (a + (a%2)*m)/2;
                source[2*index[a]/3] = i;
            }
            v = (4*v+1) % m;
        }
    }
    Vec w(2*n, scale/16), sum(n);
    for (int iter = 0; iter < rounds; ++iter) {
        U acc = 0;
        for (int i = m+J; i >= 0; --i) {
            int j = i % m;
            acc = (j%3 ? w[2*j/3] : 0) + L(ratio)*acc/scale;
            if (i >= m) continue;
            if (i >= 2*n) sum[i-2*n] = acc;
            else {
                U& x = sum[i >= n ? i-n : i];
                x = upper ? std::max(x,acc) : std::min(x,acc);
            }
        }
        U peak = 0;
        for (int i = 0; i < 2*n; ++i) {
            U x = L(c[2-i%2])*sum[source[i]]/scale;
            w[i] = x;
            peak = std::max(peak, x);
        }
        if (peak >= scale) {
            for (U& x : w) x /= 2;
        } else if (peak < scale/8) {
            for (U& x : w) x *= 4;
        }
        assert(*std::max_element(w.begin(),w.end()) < scale);
    }
    Vec weights(m);
    int v = 0;
    for (int i = 0; i < m; ++i) {
        if (i%3) weights[v] = w[2*i/3];
        v = (4*v+1) % m;
    }
    return weights;
}

void verify(int m, bool upper, const Coeffs& c, const Vec& w) {
    // The bound below prevents overflow in every partial sum.
    L total = 0;
    for (int j = 1; j <= J; ++j) total += c[j];
    assert(total < 16ull*scale);
    U least = scale, greatest = 0;
    for (int v = 0; v < m; ++v) {
        assert(w[v] < scale);
        if (v%3 == 0) assert(w[v] == 0);
        else {
            assert(w[v] > 0);
            least = std::min(least,w[v]);
            greatest = std::max(greatest,w[v]);
        }
    }

    L slack = ~L(0);
    int checked = 0;
    for (int v = 1; v < 3*m; ++v) {
        if (v%3 == 0) continue;
        int j = v%3 == 1 ? 2 : 1;
        int u = (((1 << j)*v-1)/3) % m;
        L rhs = 0;
        for (; j <= J; j += 2) {
            rhs += L(c[j])*w[u];
            u = (4*u+1) % m;
        }
        L lhs = L(scale)*w[v%m];
        assert(upper ? rhs < lhs : rhs > lhs);
        slack = std::min(slack, upper ? lhs-rhs : rhs-lhs);
        ++checked;
    }
    assert(checked == 2*m);
    if (upper) assert(slack >= 200ull*greatest);
    std::cout << (upper ? "upper" : "lower") << " rows " << checked
              << " weight range " << least << " to " << greatest
              << " minimum integer slack " << slack << std::endl;
}

int main() {
#ifdef NDEBUG
#error This checker requires assertions
#endif
    int k, mode, rounds;
    U ratio;
    while (std::cin >> k >> mode >> rounds >> ratio) {
        assert(3 <= k && k <= 15 && ratio <= 3ull*scale/5);
        Coeffs c{};
        for (int j = 1; j <= J; ++j) {
            std::cin >> c[j];
            assert(std::cin && c[j] < 2*scale);
        }
        int m = 1;
        for (int i = 0; i < k; ++i) m *= 3;
        auto w = propose(m,mode,rounds,ratio,c);
        verify(m,mode,c,w);
    }
}
