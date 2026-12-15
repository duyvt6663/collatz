// Verify lower bounds by independently reconstructing each parity word backwards.
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <cassert>
#include <string>
#include <vector>
using namespace std;
int main() {
    string line;
    int count=0;
    while(getline(cin,line)) {
        if(line.empty() || line.front()=='#') continue;
        istringstream in(line);
        int r,N,B;
        in>>r>>N>>B;
        assert(in && r>1 && r<=4 && N>0);
        vector<int> k(2*r-1);
        for(int &a:k) { in>>a; assert(in && a>0); }
        mpz_class y=-1,m=mpz_class(1)<<N;
        // Fixed -1 completes the last rise. Reverse each earlier fall and rise.
        for(int i=r-2;i>=0;--i) {
            mpz_class q;
            mpz_ui_pow_ui(q.get_mpz_t(),3,k[2*i]);
            int ok=mpz_invert(q.get_mpz_t(),q.get_mpz_t(),m.get_mpz_t());
            assert(ok);
            y=(((((y<<k[2*i+1])+1)*q)<<k[2*i])-1)&(m-1);
        }
        assert(y>0 && y<m);
        int total=0;
        for(int i=0;i<2*r-1;++i) {
            if(i%2==1) {
                assert(mpz_scan1(y.get_mpz_t(),0)==unsigned(k[i]));
                y >>= k[i];
            } else {
                ++y;
                assert(mpz_scan1(y.get_mpz_t(),0)==unsigned(k[i]));
                total+=k[i];
                mpz_class q;
                mpz_ui_pow_ui(q.get_mpz_t(),3,k[i]);
                y=(y>>k[i])*q-1;
            }
        }
        assert(total==B);
        ++count;
    }
    cout<<count<<" exact witnesses replayed\n";
}
