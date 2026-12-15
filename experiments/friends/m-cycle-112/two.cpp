// Exact two-rise maxima. GMP is used for integers only.
#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <algorithm>
#include <chrono>

using U = uint64_t;
static_assert(GMP_NUMB_BITS == 64);
int val(const mpz_class &x) {
    assert(x>0);
    return mpz_scan1(x.get_mpz_t(),0);
}
mpz_class low(const mpz_class &x, int bits) {
    mpz_class r;
    mpz_fdiv_r_2exp(r.get_mpz_t(),x.get_mpz_t(),bits);
    return r;
}
U slice(const mpz_class &c, int i) {
    if(i<0) return c.get_ui()<<(-i);
    auto x=c.get_mpz_t();
    int k=i/64, s=i%64;
    U v=mpz_getlimbn(x,k);
    return s ? (v>>s) | (U(mpz_getlimbn(x,k+1))<<(64-s)) : v;
}
int solve(int N, int t, bool report=true) {
    int best=0,wa=0,wl=0;
    // For a=N..1, c = 1/3^a mod 2^(N+64).
    mpz_class c, three, mod=mpz_class(1)<<(N+64);
    mpz_ui_pow_ui(three.get_mpz_t(),3,N);
    int ok=mpz_invert(c.get_mpz_t(),three.get_mpz_t(),mod.get_mpz_t());
    assert(ok);
    // For each possible aligned 16-bit fragment keep a mask of offsets.
    uint32_t offsets[65536]={};
    for(int a=N;a>=1;--a) {
        int A=N-a;
        auto test=[&](int l) {
            mpz_class u = !A ? mpz_class(1) : low(l ? c-(c<<l) : mpz_class(c),A);
            assert(mpz_odd_p(u.get_mpz_t()));
            mpz_class peak;
            mpz_ui_pow_ui(peak.get_mpz_t(),3,a);
            peak=peak*u-1;
            int fall=val(peak);
            int b=val((peak>>fall)+1);
            if(best<a+b) {best=a+b; wa=a; wl=fall;}
        };
        U h=slice(c,A);
        // l >= A fixes the low A bits of u. If l>A+63, h must vanish.
        if(!A || !h) test(0);
        if(A) {
            for(int l=1;l<=63;++l) {
                U mask=~U(0)>>(64-std::min(64,l+t));
                if(((h-slice(c,A-l))&mask)<=1) test(l);
            }
            // A < l <= A+63 and l >= 64
            for(int j=std::max(1,64-A);j<=63;++j)
                if(h-(U(c.get_ui())<<j)<=1) {test(0); break;}
            if(A>=64) {
                // For 64 <= l <= A, bits at A-l must match h or h-1.
                // At bit i=ceil((A-l)/32)*32 there is a full aligned fragment.
                for(int j=0;j<32;++j) {
                    offsets[uint16_t(h>>j)] |= uint32_t(1)<<j;
                    offsets[uint16_t((h-1)>>j)] |= uint32_t(1)<<j;
                }
                auto limbs=mpz_limbs_read(c.get_mpz_t());
                int len=mpz_size(c.get_mpz_t());
                for(int i=0;i<=A-64+31;i+=32) {
                    U word=i/64<len ? limbs[i/64] : 0;
                    uint32_t bits=offsets[uint16_t(word>>(i%64))];
                    while(bits) {
                        int j=__builtin_ctz(bits);
                        int l=A-i+j;
                        if(l>=64 && l<=A && h-slice(c,i-j)<=1) test(l);
                        bits &= bits-1;
                    }
                }
                for(int j=0;j<32;++j)
                    offsets[uint16_t(h>>j)] = offsets[uint16_t((h-1)>>j)] = 0;
            }
        }
        c *= 3;
        mpz_fdiv_r_2exp(c.get_mpz_t(),c.get_mpz_t(),N+64);
    }
    if(best<N+t) return 0;  // retry with a lower cutoff
    if(report) std::cout<<2<<" "<<N<<" "<<best<<" "<<wa<<" "<<wl<<" "<<best-wa<<std::endl;
    return best;
}
#ifndef EMBED
int main(int argc,char **argv) {
    for(int i=1;i<argc;++i) {
        int N=std::atoi(argv[i]);
        assert(N>0 && N<=10000000);
        int t=std::max(1,28-__builtin_clz(unsigned(N)));
        if(!solve(N,t)) {
            int b=solve(N,1);
            assert(b>N);
        }
    }
}
#endif
