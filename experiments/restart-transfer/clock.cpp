// Integer checker for the bounded clock barrier. See Clock.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using U = std::uint64_t;
using Wide = unsigned __int128;
constexpr U scale = U(1) << 44;
constexpr int J = 64;
using Coeffs = std::array<U,J+1>;

// Candidate search only. Success is decided by verify() alone.
std::vector<Wide> propose(int m, int rounds, double ratio, const Coeffs& a) {
    int n = m/3;
    std::vector<int> source(2*n), index(m);
    int v = 0;
    for (int i=0; i<m; ++i) {
        index[v]=i;
        v=(4*v+1)%m;
    }
    for (int i=0; i<n; ++i) {
        int b=(3*v+1)%m;
        for (int p=0; p<2; ++p) {
            b=(b+(b%2)*m)/2;
            source[2*index[b]/3]=i;
        }
        v=(4*v+1)%m;
    }
    std::vector<double> w(2*n,1), sums(n), next(2*n), tail(m+3);
    double c[5];
    for(int i=1;i<=4;++i) c[i]=double(a[i])/scale;
    for(int it=0;it<rounds;++it) {
        double run=0;
        for (int i=m+127;i>=0;--i) {
            int j=i>=m ? i-m : i;
            run=ratio*run+(j%3 ? w[2*j/3] : 0);
            if (i<=m+2) tail[i]=run;
        }
        double peak=0, lo=1e100;
        for (int p=1;p<=2;++p) {
            // Lower geometric envelope for this parity after its first term.
            for (int i=0;i<n;++i) {
                double best=1e100;
                for(int j=i;j<m;j+=n) {
                    double x=c[p]*(j%3?w[2*j/3]:0)+c[p+2]*tail[j+1];
                    best=std::min(best,x);
                }
                sums[i]=best;
            }
            // Preserve both parity classes until all entries are calculated.
            for (int j=2-p;j<2*n;j+=2) {
                double x=sums[source[j]];
                lo=std::min(lo,x/w[j]);
                next[j]=x;
                peak=std::max(peak,x);
            }
        }
        if (lo>1.000001) break;
        for (int j=0;j<2*n;++j) w[j]=next[j]/peak;
    }
    std::vector<Wide> out(m);
    v=0;
    for(int i=0;i<m;++i) {
        if (i%3) {
            double x=w[2*i/3];
            assert(x>=0 && x<=1);
            out[v]=Wide(x*0x1p110);
        }
        v=(4*v+1)%m;
    }
    return out;
}

bool verify(int m, const Coeffs& a, const std::vector<Wide>& w, const Coeffs& shifts) {
    // Each high product is at most 2^122, each low product at most 2^100.
    // Summing at most 32 truncated products fits in 128 bits.
    for (U x:a) assert(x<=(U(1)<<56));
    for(int v=0;v<m;++v) {
        assert(w[v] <= (Wide(1)<<110));
        if (v%3==0) assert(w[v]==0);
        else if (!w[v]) return false;
    }
    for(int v=1;v<3*m;++v) {
        if(v%3==0) continue;
        int j=v%3==1 ? 2 : 1;
        int u=(((1<<j)*v-1)/3)%m;
        Wide rhs=0;
        for (;j<=J && a[j];j+=2) {
            Wide term = (w[u]/scale)*a[j] + (w[u]%scale)*a[j]/scale;
            rhs += term >> shifts[j];
            u=(4*u+1)%m;
        }
        if (rhs<=w[v%m]) return false;
    }
    return true;
}
// phi(v)=h[v]/5. Check one admissible child in every lifted row.
void steer() {
    constexpr int m=177147; // 3^11
    std::vector<int> h(m), next(m);
    for (int it=0; it<125; ++it) {
        std::fill(next.begin(),next.end(),0);
        for (int v=1;v<3*m;++v) {
            if (v%3==0) continue;
            int best=100000;
            for (int j=1;j<=12;++j) {
                std::int64_t t=(std::int64_t(v)<<j)-1;
                if (t%3==0 && t%9!=0)
                    best=std::min(best,5*j-11+h[(t/3)%m]);
            }
            next[v%m]=std::max(next[v%m],best);
        }
        if (next==h) break;
        h.swap(next);
    }
    for (int v=1;v<3*m;++v) {
        if (v%3==0) continue;
        assert(0<=h[v%m] && h[v%m]<=36);
        bool ok=false;
        for (int j=1;j<=12;++j) {
            std::int64_t t=std::int64_t(v)*(1<<j);
            if (t%9==4 || t%9==7)
                ok |= 5*j+h[((t-1)/3)%m]-h[v%m]<=11;
        }
        assert(ok);
    }
}

int main() {
#ifdef NDEBUG
#error Checking requires assertions
#endif
    steer();
    int k,rounds;
    U ratio;
    while (std::cin>>k>>rounds>>ratio) {
        assert(6<=k && k<=14 && ratio<scale);
        Coeffs a{}, shifts{};
        for(int j=1;j<=J;++j) {
            std::cin>>a[j]>>shifts[j];
            assert(shifts[j]<=110);
            assert(std::cin);
        }
        int m=1;
        for(int i=0;i<k;++i) m*=3;
        auto w=propose(m,rounds,double(ratio)/scale,a);
        std::cout << int(verify(m,a,w,shifts)) << std::endl;
    }
}
