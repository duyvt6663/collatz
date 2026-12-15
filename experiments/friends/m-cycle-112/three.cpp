// Exact three-rise maxima. The search joins tuples (a,l) and (s,d).
#define EMBED
#include "two.cpp"
#include <vector>
using namespace std;
struct Entry { U key; int i,j,next; };

struct Triples {
    int N,S,t,best=0,wa,wl,wb,wd;
    vector<mpz_class> u, v;
    explicit Triples(int n):N(n),S(solve(n,max(1,28-__builtin_clz(unsigned(n))),false)) {
        if(!S) S=solve(n,1,false);
        assert(S>N);
        u.resize(S+1); v.resize(N+1);
        int bits=2*N+128;
        mpz_class c, m=mpz_class(1)<<bits;
        mpz_ui_pow_ui(c.get_mpz_t(),3,S);
        int ok=mpz_invert(c.get_mpz_t(),c.get_mpz_t(),m.get_mpz_t());
        assert(ok);
        for(int a=S;a>=1;--a) {
            u[a]=low(c<<a,bits);
            if(a<=N) {
                v[a]=u[a]-1;
                test(low(v[a],N));  // covers a+l >= N
            }
            c=low(3*c,bits);
        }
    }
    void test(mpz_class n) {
        assert(n>0 && mpz_odd_p(n.get_mpz_t()));
        int k[3],f[2];
        for(int i=0;i<3;++i) {
            ++n;
            k[i]=val(n);
            if(i==2) break;
            mpz_class pow;
            mpz_ui_pow_ui(pow.get_mpz_t(),3,k[i]);
            n=(n>>k[i])*pow-1;
            f[i]=val(n);
            n>>=f[i];
        }
        if(best<k[0]+k[1]+k[2]) {
            best=k[0]+k[1]+k[2];
            wa=k[0]; wl=f[0]; wb=k[1]; wd=f[1];
        }
    }
    // One value of a short fall, or the entire range of long falls.
    void join(int L,int D,int H) {
        int start=N-L, width=L+D+t;
        assert(start>=0 && width<=64);
        U mask=~U(0)>>(64-width);
        bool manyL=L==H, manyD=D==H;
        // Store the smaller side. The largest case is processed in pages.
        bool flip=manyL && !manyD;
        int size=(manyL && manyD) ? min<int64_t>(1<<26,int64_t(N)*N/2+1) : S;
        int bits=1;
        while((1<<bits)<size) ++bits;
        bits=min(bits,width-3);
        vector<int> heads(1<<bits,-1);
        vector<Entry> entries;
        entries.reserve(size);
        auto bucket=[&](U key) -> unsigned {
            return unsigned(((key>>3)*0x9e3779b97f4a7c15ULL)>>(64-bits));
        };
        auto probe=[&](U key,int i,int j) {
            // left minus right mod 2^width is one of -1,0,1,2.
            U lo=(key-(flip?2:1))&mask, hi=(lo+3)&mask;
            auto scan=[&](unsigned h) {
                for(int k=heads[h];k>=0;k=entries[k].next) {
                    const auto &e=entries[k];
                    if(((e.key-lo)&mask)>3) continue;
                    int a=flip?i:e.i, l=flip?j:e.j, s=flip?e.i:i, d=flip?e.j:j;
                    if(s<=a) continue;
                    test(low(v[a]+((u[s]-u[a]-(u[s]<<d))<<l),N));
                }
            };
            unsigned h=bucket(lo),g=bucket(hi);
            scan(h);
            if(h!=g) scan(g);
        };
        auto loop=[&](bool left,auto action) {
            if(left) {
                for(int a=1;a<=N;++a) {
                    U b=slice(u[a],start);
                    for(int l=L;l<=(manyL?N-a-1:L) && l<N-a;++l)
                        action((slice(v[a],start+l)-b)&mask,a,l);
                }
            } else {
                for(int s=2;s<=S;++s) {
                    U b=slice(u[s],start);
                    // For d+s >= N+t+H all larger d give the same window and start.
                    for(int d=D;d<=(manyD?max(H,N+t+H-s):D);++d) {
                        U x=(d+s>=start+width) ? 0 : slice(u[s],start-d);
                        action((x-b)&mask,s,d);
                    }
                }
            }
        };
        auto flush=[&]() {
            if(entries.empty()) return;
            loop(flip,probe);
            fill(heads.begin(),heads.end(),-1);
            entries.clear();
        };
        loop(!flip,[&](U key,int i,int j) {
            unsigned h=bucket(key);
            entries.push_back({key,i,j,heads[h]});
            heads[h]=int(entries.size())-1;
            if(int(entries.size())==size) flush();
        });
        flush();
    }
    void run() {
        for(t=min(26,max(2,2*(31-__builtin_clz(unsigned(N)))-4));;t=max(2,t-4)) {
            int H=min({N,19,(64-t)/2});
            for(int l=1;l<=H;++l)
                for(int d=1;d<=H;++d) join(l,d,H);
            if(best>=N+t) break;
            assert(t>2);
        }
        cout<<3<<" "<<N<<" "<<best<<" "<<wa<<" "<<wl<<" "<<wb<<" "<<wd<<" "<<best-wa-wb<<endl;
    }
};
int main(int argc,char **argv) {
    for(int i=1;i<argc;++i) {
        int n=atoi(argv[i]);
        assert(n>=1 && n<=42000);
        Triples(n).run();
    }
}
