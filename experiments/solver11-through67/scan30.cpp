#ifdef NDEBUG
#error Keep assertions enabled
#endif
// Deterministic complete forward enumeration. Fail loudly on any width overflow.
#include <cassert>
#include <cstdio>
#include <cstdint>
using U = unsigned __int128;
static int v2(U x) {
    assert(x != 0);
    return uint64_t(x) ? __builtin_ctzll(uint64_t(x)) :
        (64 + __builtin_ctzll(uint64_t(x >> 64)));
}
int main() {
    U powers[81], lim[81];
    powers[0]=1;
    for (int i=1;i<=80;++i) {
        powers[i]=3*powers[i-1];
        lim[i]=(~U(0))/powers[i];
    }
    unsigned cap[32][27]={}, first[32][27]={}, ties[32][27]={};
    uint64_t total=0;
    for (uint32_t x=1;x<(1U<<30);x+=2) {
        U v=x;
        unsigned score=0;
        int bits=32-__builtin_clz(x);
        for (int run=1;run<=24;++run) {
            assert(v != ~U(0));
            int r=v2(v+1);
            U odd=(v+1)>>r;
            assert(r>=1 && r<=80 && odd<=lim[r]);
            U w=odd*powers[r]-1;
            assert(!(w%2));
            v=w>>v2(w);
            score+=r;
            if (score>cap[bits][run]) {
                first[bits][run]=x;
                cap[bits][run]=score;
                ties[bits][run]=0;
            }
            ties[bits][run]+=score==cap[bits][run];
        }
        ++total;
    }
    for(int r=1;r<=24;++r) {
        unsigned m=0,start=0,c=0;
        for(int n=1;n<=30;++n) {
            if (cap[n][r]>m) {
                start=first[n][r];
                m=cap[n][r];
                c=0;
            }
            if (m==cap[n][r]) c+=ties[n][r];
            std::printf("%d %d %u %u %u\n",r,n,m,start,c);
        }
    }
    assert(total==(1ULL<<29));
}
