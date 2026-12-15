// Independent, slower upper-bound check for the 17-point certificate.
// No rolling inverses, join, clipping of final fall values or hash tables.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;

uint64_t word(const mpz_class &x,int start) {
    assert(start>=0);
    int j=start/64;
    unsigned n=start%64;
    uint64_t lo=mpz_getlimbn(x.get_mpz_t(),j);
    if(!n) return lo;
    uint64_t hi=mpz_getlimbn(x.get_mpz_t(),j+1);
    return (lo>>n)|(hi<<(64-n));
}

void check(int r,int N,int B) {
    static_assert(GMP_NUMB_BITS==64);
    assert((r==2 || r==3) && B>=N+r-1);
    mpz_class mask=(mpz_class(1)<<N)-1;
    mpz_class M=mpz_class(1)<<(N+64);
    auto replay=[&](mpz_class n) {
        n &= mask;
        assert(n>0 && mpz_odd_p(n.get_mpz_t()));
        int sum=0;
        for(int i=0;i<r;++i) {
            n+=1;
            int k=mpz_scan1(n.get_mpz_t(),0);
            sum+=k;
            if(i==r-1) break;
            mpz_class p;
            mpz_ui_pow_ui(p.get_mpz_t(),3,k);
            n=p*(n>>k)-1;
            n>>=mpz_scan1(n.get_mpz_t(),0);
        }
        assert(sum<=B);
    };
    // One inverse at whole precision, then ordinary powers mod M.
    mpz_class inv;
    int ok=mpz_invert(inv.get_mpz_t(),mpz_class(3).get_mpz_t(),M.get_mpz_t());
    assert(ok);
    vector<mpz_class> u(r==2?2:N+1);
    u[0]=1;
    mpz_class current=1;
    if(r==3)
        for(int a=1;a<=N;++a) u[a]=(2*inv*u[a-1])%M;
    auto last=[&](const mpz_class& y,const mpz_class& z,int s,int l) {
        replay(y); // s+l+d >= N
        uint64_t hi=word(y,N);
        for(int d=1;d<N-s-l;++d) {
            unsigned width=min(64,B+1-N+l+d);
            uint64_t delta=hi-word(z,N-l-d);
            if((delta & (~uint64_t(0)>>(64-width)))<=1)
                replay(y-(z<<(l+d)));
        }
    };
    for(int a=1;a<=N;++a) {
        // 3 u_a = 2 u_(a-1) (mod M). Choose the lift divisible by 3.
        current<<=1;
        while(!mpz_divisible_ui_p(current.get_mpz_t(),3)) current+=M;
        current/=3;
        current%=M;
        mpz_class v=current-1;
        if(r==2) last(v,current,a,0);
        else {
            assert(current==u[a]);
            replay(v);
            for(int l=1;a+l<N;++l) {
                mpz_class z=v-(current<<l);
                replay(z);
                for(int s=a+1;s+l<N;++s)
                    last((z+(u[s]<<l))&(M-1),u[s],s,l);
            }
        }
    }
    cout<<r<<" "<<N<<" "<<B<<endl;
}
int main() {
    int r,n,b;
    while(cin>>r>>n>>b) check(r,n,b);
}
