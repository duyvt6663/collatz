// Exhaustive pair search. Only inputs: bit size and optional first-rise slice.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
using namespace std;
using U = mp_limb_t;
static_assert(GMP_NUMB_BITS == 64);

U word(const U *p, int k) {
    int r=k%64;
    p+=k/64;
    return r ? (p[0]>>r)|(p[1]<<(64-r)) : *p;
}
struct Search {
    int n,t, best=0, first=0, gap=0, hits=0;
    // Unique offset (1..128), or 255 when offsets collide.
    array<unsigned char,65536> index{};
    void replay(int a, int d, const U *p) {
        mpz_class m=1;
        if (a<n) {
            mpz_import(m.get_mpz_t(),(n-a+63)/64,-1,sizeof(U),0,0,p);
            if (d<n-a) m-=m<<d;
            mpz_fdiv_r_2exp(m.get_mpz_t(),m.get_mpz_t(),n-a);
        }
        mpz_class peak;
        mpz_ui_pow_ui(peak.get_mpz_t(),3,a);
        peak=peak*m-1;
        int f=mpz_scan1(peak.get_mpz_t(),0);
        peak=(peak>>f)+1;
        int s=a+mpz_scan1(peak.get_mpz_t(),0);
        if (s>=n+t) {
            ++hits;
            if (s>best) best=s,first=a,gap=f;
        }
    }
    void row(int a,const U *p) {
        int A=n-a;
        if (!A) return replay(a,0,p);
        U target=word(p,A);
        // d>=A: the low A bits already determine m.
        // A hit needs target = 2^(d-A)*c (mod 2^min(64,d+t)).
        if (A<=2*a && (A<64 || !target || (*p<<__builtin_ctzll(target))==target))
            replay(a,A,p);
        for (int d=1; d<min(160,A); ++d) {
            U diff=target-word(p,A-d);
            if (t+d<64) diff&=(U(1)<<(t+d))-1;
            if (diff<=1) replay(a,d,p);
        }
        if (A<=160) return;
        // In each group of 128 candidate starting positions, sample a
        // single aligned halfword at the right endpoint. Keep both borrows.
        U keys[2][3];
        for(int j=0;j<3;j++) keys[0][j]=word(p,A+64*j);
        U borrow=1;
        for(int j=0;j<3;j++) {
            keys[1][j]=keys[0][j]-borrow;
            borrow &= (keys[0][j]==0);
        }
        uint16_t samples[256];
        int count=0;
        for(int i=0;i<128;i++) {
            for(int b=0;b<=1;b++) {
                uint16_t k=word(keys[b],i);
                if (b && k==samples[count-1]) continue;
                samples[count++]=k;
                index[k]=index[k]?255:i+1;
            }
        }
        auto verify=[&](int j) {
            if(j>=0 && j<=A-160 && target-word(p,j)<=1)
                replay(a,A-j,p);
        };
        // 3^a m+2^d-1 is a positive multiple of 2^(A+t+d),
        // hence d <= 2a. This also removes highly periodic false hits.
        for(int k=max(0,A-2*a)/128*128; k<A-160+128; k+=128) {
            uint16_t z=p[k/64];
            int off=index[z];
            if (!off) continue;
            if (off!=255) verify(k-off+1);
            else for(int i=0;i<128;i++)
                if(uint16_t(word(keys[0],i))==z || uint16_t(word(keys[1],i))==z)
                    verify(k-i);
        }
        for(int i=0;i<count;i++) index[samples[i]]=0;
    }
    void run(int lo,int hi) {
        // Work downwards in tiles. Recompute the leading reciprocal
        // so the following inner loop only needs N-lo+256 bits.
        for(int end=hi;end>=lo;) {
            int start=max(lo,end-65535), size=(n-start+320)/64;
            mpz_class mod=mpz_class(1)<<(64*size), c;
            mpz_ui_pow_ui(c.get_mpz_t(),3,end);
            int ok=mpz_invert(c.get_mpz_t(),c.get_mpz_t(),mod.get_mpz_t());
            assert(ok);
            vector<U> data(size);
            mpz_export(data.data(),nullptr,-1,sizeof(U),0,0,c.get_mpz_t());
            for(int a=end;a>=start;--a) {
                row(a,data.data());
                if(a>start) mpn_mul_1(data.data(),data.data(),size,3);
            }
            end=start-1;
        }
    }
};
int main(int argc,char **argv) {
    auto begin=chrono::steady_clock::now();
    assert(argc==2 || argc==4);
    int n=stoi(argv[1]),lo=argc==2?1:stoi(argv[2]),hi=argc==2?n:stoi(argv[3]);
    assert(1<=lo && lo<=hi && hi<=n && n<=6000000);
    Search s{n,max(1,26-__builtin_clz(unsigned(n)))};
    s.run(lo,hi);
    cout<<"pair "<<n<<" "<<lo<<" "<<hi<<" "<<s.t<<" "<<s.best<<" "<<s.first<<" "<<s.gap<<" "<<s.best-s.first<<" "<<s.hits<<" "<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
}
