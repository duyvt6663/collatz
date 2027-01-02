// c++ -std=c++17 -O3 blocks.cpp -o blocks && ./blocks
// A residue survives depth n if every allowed inverse representative
// word of 1..n letters has time at least twice its length.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace {
using Int = std::int64_t;
constexpr int dense = 17;
constexpr int depth = 31;
constexpr Int width = 129140163; // 3^17
std::array<Int, depth+1> power{};
std::vector<std::int8_t> bound(1, 0);

// e is one of 3-r,4+r where r = y mod 3. The signed numerator
// is nonnegative and < 1.2 * 10^17 for y < 3^31, 1 <= e <= 6.
Int inverse(Int y, int e) {
    return (((3*y+1+e%2) << e)-7)/9;
}

// cost = sum of time minus twice depth for the path to here.
// n > dense. A successful extension makes the cost negative.
bool succeeds(Int y, int n, int cost) {
    int r = static_cast<int>(y%3);
    for (int e : {3-r, 4+r}) {
        int next = cost+e-2;
        if (next < 0) return true;
        Int x = inverse(y,e);
        int tested = next+bound[x%width];
        if (tested < 0) return true;
        // Each step after a dense-length prefix can save at most one.
        if (tested >= n-1-dense) continue;
        if (succeeds(x%power[n-1],n-1,next)) return true;
    }
    return false;
}
}

int main() {
    power[0] = 1;
    for (int n=1; n<=depth; ++n) power[n]=3*power[n-1];
    if (power[dense]!=width) return 1;
    std::vector<Int> survivors;
    for (int n=1; n<=dense; ++n) {
        std::vector<std::int8_t> value(power[n]);
        Int count=0;
        for (int r=0; r<3; ++r) {
            for (Int y=r; y<power[n]; y+=3) {
                int best=0;
                for (int e : {3-r,4+r}) {
                    Int x=inverse(y,e)%power[n-1];
                    best=std::min(best,e-2+bound[x]);
                }
                value[y]=static_cast<std::int8_t>(best);
                if (best==0) {
                    ++count;
                    if (n==dense) survivors.push_back(y);
                }
            }
        }
        std::printf("%2d %lld\n",n,static_cast<long long>(count));
        bound.swap(value);
    }
    for (int n=dense+1; n<=depth; ++n) {
        std::vector<Int> fresh;
        for (Int x : survivors) {
            for (int t=0; t<3; ++t) {
                Int y=x+t*power[n-1];
                if (!succeeds(y,n,0)) fresh.push_back(y);
            }
        }
        survivors.swap(fresh);
        std::printf("%2d %zu\n",n,survivors.size());
    }
    return survivors.empty() ? 0 : 1;
}
