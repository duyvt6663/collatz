// Optional extension. Split just before the penultimate rise.
#define EMBED
#include "two.cpp"
#include <vector>
#include <array>
using namespace std;
struct Entry { U key; int b,e,next; };
template<int R> struct Longer {
    int N,t,best=0;
    bool cycle;
    int longest=0;
    uint64_t checks=0;
    array<int,2*R-1> witness{};
    vector<mpz_class> u;
    explicit Longer(int n,bool restrict_cycle):N(n),cycle(restrict_cycle),u(n+65) {
        int bits=2*N+128;
        mpz_class c, m=mpz_class(1)<<bits;
        mpz_ui_pow_ui(c.get_mpz_t(),3,N+64);
        int ok=mpz_invert(c.get_mpz_t(),c.get_mpz_t(),m.get_mpz_t());
        assert(ok);
        for(int a=N+64;a>=1;--a) {
            u[a]=low(c<<a,bits);
            c=low(3*c,bits);
        }
    }
    void test(mpz_class n) {
        assert(n>0 && mpz_odd_p(n.get_mpz_t()));
        int total=0;
        array<int,2*R-1> runs;
        for(int i=0;i<2*R-1;++i) {
            if(i%2==0) ++n;
            runs[i]=val(n);
            if(i%2==0) total+=runs[i];
            if(i==2*R-2) break;
            n>>=runs[i];
            if(i%2==0) {
                mpz_class pow;
                mpz_ui_pow_ui(pow.get_mpz_t(),3,runs[i]);
                n=n*pow-1;
            }
        }
        if(cycle && total>N) {
            // n is one more than the start of the last rise. Complete the rise,
            // then require a literal visit below 2^71. No heuristic cutoff.
            mpz_class pow;
            mpz_ui_pow_ui(pow.get_mpz_t(),3,runs.back());
            n=(n>>runs.back())*pow-1;
            int j=0;
            while(mpz_sizeinbase(n.get_mpz_t(),2)>71) {
                if(++j>100000) {
                    cerr<<"descent unresolved"<<endl;
                    exit(1);
                }
                if(mpz_odd_p(n.get_mpz_t())) n=3*n+1;
                n>>=1;
            }
            ++checks;
            longest=max(j,longest);
        }
        if(total>best) {best=total; witness=runs;}
    }
    void join(int s,int L,int D,int H) {
        // L=min(l+d,H). For L=H group ALL e >= 1, otherwise D=min(e,H).
        int start=N-L, width=L+D+t, end=start+width;
        assert(start>=0 && width<=64 && end<=N+64);
        U mask=~U(0)>>(64-width);
        bool all=L==H || D==H;
        int bits=1;
        while((1<<bits)<(all?(end-s)*(end-s):end-s)) ++bits;
        bits=min(bits,width-3);
        vector<int> heads(1<<bits,-1);
        vector<Entry> entries;
        auto bucket=[&](U key) -> unsigned {
            return unsigned(((key>>3)*0x9e3779b97f4a7c15ULL)>>(64-bits));
        };
        for(int b=s+1;b<=end;++b) {
            U right=slice(u[b],start);
            for(int e=D;e<=(all?max(D,end-b):D);++e) {
                U x=b+e>=end ? 0 : slice(u[b],start-e);
                U key=(x-right)&mask;
                unsigned h=bucket(key);
                entries.push_back({key,b,e,heads[h]});
                heads[h]=int(entries.size())-1;
            }
        }
        U left=slice(u[s],start);
        // base is the sum through +2^l u_s, before subtracting 2^(l+d) u_s.
        auto prefix=[&](const mpz_class& base,int l) {
                for(int d=max(1,L-l);d<=(L==H?N-s-l-1:L-l);++d) {
                    U key=(slice(base,start+l+d)-left)&mask;
                    U lo=(key-2)&mask,hi=(key+1)&mask;
                    auto scan=[&](unsigned h) {
                        for(int i=heads[h];i>=0;i=entries[i].next) {
                            const auto &r=entries[i];
                            if(((r.key-lo)&mask)>3) continue;
                            mpz_class z=u[r.b]-(u[r.b]<<r.e)-u[s];
                            test(low(base+(z<<(l+d)),N));
                        }
                    };
                    unsigned p=bucket(lo),q=bucket(hi);
                    scan(p);
                    if(p!=q) scan(q);
                }
        };
        int limit=L==H?N-s-2:L-1;
        for(int a=1;a<s;++a) {
            for(int l=1;l<=limit;++l) {
                mpz_class first=u[a]-1+((u[s]-u[a])<<l);
                if constexpr (R==4) {
                    prefix(low(first,2*N+64),l);
                } else {
                    for(int b=a+1;b<s;++b) {
                        mpz_class part=u[a]-1+((u[b]-u[a])<<l);
                        for(int f=l+1;f<=limit;++f)
                            prefix(low(part+((u[s]-u[b])<<f),2*N+64),f);
                    }
                }
            }
        }
    }
    // Prefixes that have used up N bits. z is the residue through +2^l u_s.
    void cross(const mpz_class& z,int l,int s,int left) {
        test(low(z,N)); // next fall takes us to or past N
        if(!left) return;
        for(int f=l+1;f+s<N;++f) {
            mpz_class w=z-(u[s]<<f);
            test(low(w,N)); // next rise takes us to or past N
            for(int b=s+1;f+b<N;++b)
                cross(w+(u[b]<<f),f,b,left-1);
        }
    }
    void run() {
        for(int a=1;a<=N;++a) cross(u[a]-1,0,a,R-3);
        for(t=cycle ? 1 : max(3,3*(31-__builtin_clz(unsigned(N)))-6);;t=max(3,t-4)) {
            int H=16;
            for(int s=R-2;s<=N-(R-1);++s)
                for(int l=R-2;l<=H && l<N-s;++l)
                    for(int d=1;d<=(l==H?1:H);++d) join(s,l,d,H);
            if(cycle) {
                assert(checks>0);
                cout<<"cycle "<<R<<" "<<N<<" "<<checks<<" "<<longest<<endl;
                return;
            }
            if(best>=N+t) break;
            assert(t>3);
        }
        cout<<R<<" "<<N<<" "<<best;
        for(int k:witness) cout<<" "<<k;
        cout<<endl;
    }
};
int main(int argc,char **argv) {
    for(int i=1;i<argc;++i) {
        int n=atoi(argv[i]);
        assert(n && n>=-1000 && n<=1000);
        if(argv[i][0]=='+' && n<=200) Longer<5>(n,true).run();
        else Longer<4>(abs(n),n<0).run();
    }
}
