// Four-rise enumeration with an optional table for each dyadic window.
// Compile with a C++17 compiler and GMP. See README.md for the proof of coverage.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "Keep the assertions enabled."
#endif

namespace {
using Z = mpz_class;
using U = std::uint64_t;
static_assert(GMP_NUMB_BITS == 64);

Z low(const Z& x, int bits) {
    Z y;
    mpz_fdiv_r_2exp(y.get_mpz_t(), x.get_mpz_t(), bits);
    return y;
}

U word(const Z& x, int start) {
    assert(x>=0 && start > -64);
    auto p = x.get_mpz_t();
    if (start<0) return U(mpz_getlimbn(p,0)) << (-start);
    int i = start / 64, j = start % 64;
    U z = mpz_getlimbn(p, i);
    return !j ? z : (z >> j) | (U(mpz_getlimbn(p, i+1)) << (64-j));
}

struct Key {
    U head;
    int idx;
};

struct Check {
    int N, B, k, bits, shift;
    Z M, R;
    std::vector<Z> Uval, pow3, C;
    std::vector<Key> directory;
    std::vector<int> offset;
    U prefixes=0, on_edge=0, candidates=0, matches=0, starts=0;
    int best=0;
    std::set<Z> maximizers;

    explicit Check(int n, int b) : N(n), B(b), k(b+1), bits(1),
        M(Z(1)<<k), R(Z(1)<<(k+N)), Uval(k), pow3(2*N+b+32) {
        assert(0<N && N<k);
        // k = B+1 means that even trajectories attaining B must occur.
        Z inv3;
        Z three=3;
        int ok = mpz_invert(inv3.get_mpz_t(),three.get_mpz_t(),R.get_mpz_t());
        assert(ok);
        Uval[0]=1;
        pow3[0]=1;
        for (int i=1; i<int(pow3.size()); ++i) pow3[i]=3*pow3[i-1];
        for (int i=1; i<k; ++i) {
            Uval[i]=low(2*inv3*Uval[i-1],k+N);
            assert(low(Uval[i]*pow3[i],k+N)==(Z(1)<<i));
        }
    }

    // The normalized search moves at most T steps into the first rise.
    // P=N+B+1 stays fixed. The low modulus drops by T bits.
    int T=0;
    U tables=0;
    void make_directory(int t) {
        T=t;
        k=B+1-T;
        M=Z(1)<<k;
        C.clear();
        C.push_back(0);
        for (int i=3; i<k; ++i)
            for (int e=1; e<=k-i; ++e)
                C.push_back(low((Uval[i]<<e)-Uval[i],k));
        tables+=C.size();
        // Since f >= 2T+2, we still have k+T+2-N useful bits.
        bits=1;
        while (bits<k+T+1-N && bits<21 && (U(1)<<bits)<2*C.size()) ++bits;
        shift=64-bits;
        int m=1<<bits;
        offset.assign(m+1,0);
        for (int i=0; i<int(C.size()); ++i) {
            U h=word(C[i],k-64);
            ++offset[(h>>shift)+1];
        }
        for (int j=0; j<m; ++j) offset[j+1]+=offset[j];
        auto cursors=offset;
        directory.resize(C.size());
        for (int i=0; i<int(C.size()); ++i) {
            U h=word(C[i],k-64);
            directory[cursors[h>>shift]++]={h,i};
        }
        for (int j=0; j<m; ++j) assert(cursors[j]==offset[j+1]);
    }

    static int zeros(const Z& x) {
        assert(x>0);
        return int(mpz_scan1(x.get_mpz_t(),0));
    }

    void replay(const Z& n) {
        assert(n>0 && n<(Z(1)<<N) && mpz_odd_p(n.get_mpz_t()));
        ++starts;
        Z x=n;
        int odds=0;
        for (int i=0; i<4; ++i) {
            ++x;
            int a=zeros(x);
            assert(a>0);
            odds+=a;
            if (i==3) break;
            assert(a<int(pow3.size()));
            x=((x>>a)*pow3[a])-1;
            int l=zeros(x);
            assert(l>0);
            x>>=l;
        }
        if (odds>best) {
            best=odds;
            maximizers.clear();
        }
        if (odds==best) maximizers.insert(n);
        if (odds>B) {
            std::cerr<<"violation "<<N<<" "<<n<<" "<<odds<<"\n";
            std::exit(1);
        }
    }

    void edge(const Z& n) {
        ++on_edge;
        replay(low(n,N));
    }

    // Recover every possible original input from a normalized one.
    // Reversal shrinks z, so do not stop if z is initially too large.
    void restore(Z z) {
        for (int i=0; ; ++i) {
            if (mpz_sizeinbase(z.get_mpz_t(),2)<=size_t(N)) replay(z);
            if (i==T) break;
            ++z;
            if (!mpz_divisible_ui_p(z.get_mpz_t(),3)) break;
            z=(z/3)*2-1;
        }
    }

    void query(const Z& z, const Z& S, U sHead, int f) {
        ++prefixes;
        // The unknown low bits of the two summands each cost < 1 unit
        // at bit k-64. Negative bit positions have zeros.
        // All subtractions in U use the circular difference.
        U top=word(z,f+k-64)-sHead;
        int width=std::max(0,N+T-f-(k-64));
        assert(width<shift && shift<64);
        U limit=(U(1)<<width)+1;
        assert(limit<(U(1)<<shift));
        auto sub=[&](int j) {
            for (int i=offset[j]; i<offset[j+1]; ++i) {
                const auto& r=directory[i];
                if (top-r.head>limit) continue;
                ++candidates;
                Z n=low(z-((S+C[r.idx])<<f),k+f);
                if (mpz_sizeinbase(n.get_mpz_t(),2)<=size_t(N+T)) {
                    ++matches;
                    restore(n);
                }
            }
        };
        int j=top>>shift;
        sub(j);
        if ((top-limit)>>shift!=U(j)) sub((top-limit)>>shift);
    }

    void normalized() {
        for (int a=1; a<=N; ++a) {
            const Z& A=Uval[a];
            edge(A-1);
            for (int l=1; l<N-a; ++l) edge(A-1+((R-A)<<l));
        }
        for (int W=1; 2*W+2<=N; W*=2) {
            make_directory(W-1);
            for (int a=1; a<N-2*W; a+=W) {
                const Z& A=Uval[a];
                for (int s=a+1; s+2*W<=N; ++s) {
                    const Z& S=Uval[s];
                    const U half=word(S,k-64);
                    const bool strip=N-s<4*W+T;
                    const int end=strip ? N+T-s : 4*W;
                    for (int l=1; l<std::min(4*W,N-s); ++l) {
                        const Z z=A-1+((R-A+S)<<l);
                        if (strip) {
                            ++on_edge;
                            restore(low(z,N+T));
                        }
                        for (int f=std::max(l+1,2*W); f<end; ++f)
                            query(z,S,half,f);
                    }
                }
            }
        }
    }

    void original() {
        make_directory(0);
        for (int a=1; a<=N; ++a) {
            const Z& A=Uval[a];
            edge(A-1);
            for (int l=1; l<N-a; ++l) {
                Z left=A-1+((R-A)<<l);
                edge(left);
                for (int s=a+1; s<N-l; ++s) {
                    const Z& S=Uval[s];
                    Z z=left+(S<<l);
                    edge(z);
                    U half=word(S,k-64);
                    for (int f=l+1; f<N-s; ++f) query(z,S,half,f);
                }
            }
        }
        assert(on_edge==U(N)+U(N-1)*(N-2)/2+U(N-1)*(N-2)*(N-3)/6);
        assert(prefixes==U(N-1)*(N-2)*(N-3)*(N-4)/24);
    }

    void run(bool report=true, bool dyadic=false) {
        auto begin=std::chrono::steady_clock::now();
        if (dyadic) normalized(); else original();
        auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin);
        assert(best==B);
        if (!report) return;
        std::cout<<"N="<<N<<" max="<<best<<" entries="<<tables<<" edge="<<on_edge
                 <<" joins="<<prefixes<<" filtered="<<candidates<<" matches="<<matches
                 <<" replayed="<<starts<<" maximizers="<<maximizers.size()<<"\n";
        for (auto& v:maximizers) std::cout<<"  n="<<v<<"\n";
        std::cout<<"  time="<<elapsed.count()<<"s"<<std::endl;
    }
};

// Independent forward iteration. No division into runs via valuations,
// no inverse residues, no directory. Compare *all* attaining starts.
static int forward(Z x) {
    int total=0;
    for (int r=0; r<4; ++r) {
        while (mpz_odd_p(x.get_mpz_t())) {
            x=(3*x+1)>>1;
            ++total;
        }
        while (mpz_even_p(x.get_mpz_t())) x>>=1;
    }
    return total;
}

void selftest() {
    std::set<Z> winners;
    int best=0;
    for (int n=1; n<=20; ++n) {
        for (int x=(1<<(n-1))|1; x<(1<<n); x+=2) {
            int t=forward(x);
            if (t>best) {
                winners.clear();
                best=t;
            }
            if (t==best) winners.insert(Z(x));
        }
        Check c(n,best);
        c.run(false);
        assert(c.best==best && c.maximizers==winners);
        Check alt(n,best);
        alt.run(false,true);
        assert(alt.best==best && alt.maximizers==winners);
        std::cout<<"self-test N="<<n<<" max="<<best<<" maximizers="<<winners.size()<<" ok\n";
    }
}
}

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--test") {
        selftest();
        return 0;
    }
    bool dyadic=argc>1 && std::string(argv[1])=="--dyadic";
    if (dyadic) { ++argv; --argc; }
    if (argc>2) return 1;
    const int caps[][2]={{74,89},{78,91},{125,144},{203,223},{333,354},{532,554},{852,879}};
    int used=0;
    for (const auto& row : caps) {
        if (argc>1 && std::string(argv[1])!=std::to_string(row[0])) continue;
        Check c(row[0],row[1]);
        c.run(true,dyadic);
        for (const auto& x:c.maximizers) assert(forward(x)==c.B);
        ++used;
    }
    return used==0;
}
