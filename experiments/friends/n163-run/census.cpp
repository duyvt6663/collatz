// Extra check of raw 27-bit replay totals. No block table, flags or split.
// Also obtain the population at 23 bits for comparison.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using U = unsigned long long;
using W = __uint128_t;
constexpr U cap = 101157272576ULL;
constexpr int lanes = 8;
struct Stats {
    U words23=0, seeds23=0, words27=0, seeds27=0, blocks=0, hits=0;
    int latest=0;
} counts[lanes];

void scan(int id) {
    Stats s;
    U lo = U(id)<<24;
    for (U r=lo; r<lo+(1ULL<<24); ++r) {
        U x=r, p=1;
        int n=0;
        while (n<27) {
            if (x%2) {
                x += x/2 + 1;
                p *= 3;
            } else x /= 2;
            ++n;
            if (p <= (1ULL<<n)) break;
            if (n==23 && r<(1ULL<<23)) {
                ++s.words23;
                s.seeds23 += ((cap-r)>>23)+1;
            }
        }
        if (n!=27 || p <= (1ULL<<27)) continue;
        ++s.words27;
        for (U t=0; t<=((cap-r)>>27); ++t) {
            U y=r+(t<<27);
            W z=x+W(t)*p;
            ++s.seeds27;
            int j=27;
            while (z>y) {
                assert(j<4000 && z<(W(1)<<110));
                ++s.blocks;
                for (int i=0; i<10; ++i) {
                    z = (z&1) ? z+(z>>1)+1 : z>>1;
                    ++j;
                    if (z==139105294994ULL || z==184775702690ULL) {
                        std::printf("hit %llu %d %llu\n",y,j,U(z));
                        ++s.hits;
                    }
                }
            }
            s.latest=std::max(s.latest,j);
        }
    }
    counts[id]=s;
}

int main() {
    std::thread pool[lanes-1];
    for(int i=1; i<lanes; ++i) pool[i-1]=std::thread(scan,i);
    scan(0);
    for(auto& worker:pool) worker.join();
    Stats sum;
    for(auto s:counts) {
        sum.words23+=s.words23; sum.seeds23+=s.seeds23;
        sum.words27+=s.words27; sum.seeds27+=s.seeds27;
        sum.blocks+=s.blocks; sum.hits+=s.hits;
        sum.latest=std::max(sum.latest,s.latest);
    }
    std::printf("23: %llu %llu\n27: %llu %llu %llu %llu latest %d\n",
        sum.words23,sum.seeds23,sum.words27,sum.seeds27,sum.blocks,sum.hits,sum.latest);
    assert(sum.words27==1762293 && sum.seeds27==1328205827 &&
           sum.blocks==3467803794 && sum.hits==4);
}
