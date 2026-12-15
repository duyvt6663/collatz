// Check one compact witness per input line: r, N, claimed total,
// steps from last peak (-1 skips descent), 2r-1 run lengths.
#include <gmpxx.h>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
mpz_class power(int a) {
    mpz_class q;
    mpz_ui_pow_ui(q.get_mpz_t(),3,a);
    return q;
}
int main() {
    int r,n,S,steps,count=0;
    while(cin>>r>>n>>S>>steps) {
        assert(2<=r && r<=5 && S>n);
        array<int,9> w;
        for(int j=0;j<2*r-1;j++) {
            cin>>w[j];
            assert(cin && w[j]>0);
        }
        // Work backwards as one rational number, invert once at the end.
        mpz_class num=-1,den=1,inv,mod=mpz_class(1)<<n;
        for(int i=2*r-4;i>=0;i-=2) {
            num<<=w[i+1];
            num+=den;
            num<<=w[i];
            den*=power(w[i]);
            num-=den;
        }
        int ok=mpz_invert(inv.get_mpz_t(),den.get_mpz_t(),mod.get_mpz_t());
        assert(ok);
        num*=inv;
        mpz_class y;
        mpz_mod(y.get_mpz_t(),num.get_mpz_t(),mod.get_mpz_t());
        assert(y>0 && y<mod && mpz_odd_p(y.get_mpz_t()));
        for(int j=0;j<2*r-1;j++) {
            if(j%2==0) {
                ++y;
                assert(mpz_divisible_2exp_p(y.get_mpz_t(),w[j]));
                y>>=w[j];
                assert(mpz_odd_p(y.get_mpz_t()));
                y=y*power(w[j])-1;
                S-=w[j];
            } else {
                assert(mpz_divisible_2exp_p(y.get_mpz_t(),w[j]));
                y>>=w[j];
                assert(mpz_odd_p(y.get_mpz_t()));
            }
        }
        assert(S==0);
        if(steps>=0) {
            mpz_class X=mpz_class(1)<<71;
            while(y>=X) {
                assert(steps>0);
                --steps;
                if(mpz_odd_p(y.get_mpz_t())) y=3*y+1;
                y/=2;
            }
            assert(!steps);
        }
        count++;
    }
    cout<<count<<" witnesses checked"<<endl;
}
