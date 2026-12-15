// Odd-initial words. Nonnegative t is an attempted cutoff, not an upper bound.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
static_assert(GMP_NUMB_BITS==64);
using Word=array<int,9>;
struct Counts {
    U crosses=0, prefixes=0, tested=0, hits=0, sum=0, sq=0;
    int best=0, longest=-1;
    Word win{}, slow{};
};
struct Search: Counts {
    const int r,n,t;
#ifdef MULTIPLICITY
    #include "multiplicity.inc"
#endif
    const bool cycle;
    vector<mpz_class> u,pow3;
    // Each row has 64 zero bits on the low side, plus implicit zeros
    // for negative offsets. Oversized precision allows all positive shifts.
    int stride;
    vector<U> table;
    Search(int r,int n,int t,bool cycle):r(r),n(n),t(t),cycle(cycle),
        u(n+96),pow3(n<1000?n+1:0),stride((2*n+320)/64),table(stride*u.size()) {
        assert(n>=1 && n<=37000 && r>=3 && r<=5 && t>=1 && t<=32);
        mpz_class mod=mpz_class(1)<<(2*n+128), c;
        int hi=u.size()-1;
        mpz_ui_pow_ui(c.get_mpz_t(),3,hi);
        int ok=mpz_invert(c.get_mpz_t(),c.get_mpz_t(),mod.get_mpz_t());
        assert(ok);
        for(int i=hi;i>=0;i--) {
            u[i]=c<<i;
            mpz_fdiv_r_2exp(u[i].get_mpz_t(),u[i].get_mpz_t(),2*n+128);
            mpz_export(&table[i*stride+1],nullptr,-1,8,0,0,u[i].get_mpz_t());
            c*=3;
            mpz_fdiv_r_2exp(c.get_mpz_t(),c.get_mpz_t(),2*n+128);
        }
        for(int i=0;i<int(pow3.size());++i) {
            if(i==0) pow3[i]=1;
            else pow3[i]=pow3[i-1]*3;
        }
    }
    U bits(int i,int j) const {
        if(j<=-64) return 0;
        j+=64;
        auto p=&table[i*stride+j/64];
        int k=j&63;
        return k ? (*p>>k)|(p[1]<<(64-k)) : *p;
    }
    // A compact witness is the alternating length vector. The candidate
    // is unique once the vector includes N bits of parity.
    void replay(mpz_class const &z,int f=-1,int b=0,int e=0,int D=0) {
        ++tested;
        mpz_class y;
        mpz_fdiv_r_2exp(y.get_mpz_t(),z.get_mpz_t(),n);
        U start=mpz_get_ui(y.get_mpz_t());
        assert(start&1);
        int S=0;
        Word w{};
        for(int i=0;i<r;i++) {
            ++y;
            int k=mpz_scan1(y.get_mpz_t(),0);
            assert(k>0);
            S+=k;
            w[2*i]=k;
            if(i==r-1 && S<n+t) return;
            y>>=k;
            if(k<int(pow3.size())) y*=pow3[k];
            else {
                mpz_class p;
                mpz_ui_pow_ui(p.get_mpz_t(),3,k);
                y*=p;
            }
            --y;
            if(i<r-1) {
                int d=mpz_scan1(y.get_mpz_t(),0);
                assert(d>0);
                y>>=d;
                w[2*i+1]=d;
                if(i==r-2 && f>=0) {
                    // Only accept the canonical (possibly truncated) suffix.
                    int limit=n+t+D;
                    if(min(S,limit)!=b || min(d,max(D,limit-b))!=e ||
                       (r!=3 && min(d,cutD(f))!=D)) return;
                }
            }
        }
#ifdef MULTIPLICITY
        assert(cycle && r>=4);
        multiplicity(w);
#endif
        ++hits;
        sum+=start;
        sq+=start*start;
        if(S>best) best=S, win=w;
        if(cycle) {
            int steps=0;
            while(mpz_sizeinbase(y.get_mpz_t(),2)>71) {
                if(mpz_odd_p(y.get_mpz_t())) y=y*3+1;
                y>>=1;
                if(++steps>100000) abort();
            }
            if(steps>longest) longest=steps,slow=w;
        }
    }
    int cutD(int f) const { return r==3 ? H() : (f<16 ? 16 : 1); }
    int H() const {return min(n,(64-t)/2);}
    // Enumerate runs by the locations of switches strictly before bit N.
    // Stop at 2r-5 switches. All these N-bit words fix the input.
    void terminal(int switches,int s,int f,mpz_class const &z) {
        ++crosses;
        replay(z);
        if(switches==2*r-5) return;
        for(int len=1;s+f+len<n;++len) {
            if(switches%2) terminal(switches+1,s,f+len,z-(u[s]<<(f+len)));
            else terminal(switches+1,s+len,f,z+(u[s+len]<<f));
        }
    }
    void match(Word const &p,int b,int e,int D) {
        mpz_class z=-1;
        int f=0;
        for(int i=0;i<r-2;++i) {
            z+=u[p[2*i]]<<f;
            f=p[2*i+1];
            z-=u[p[2*i]]<<f;
        }
        z+=u[b]<<f;
        z-=u[b]<<(f+e);
        if(r==3) {
            // All higher digits are available for an untruncated suffix.
            int width=t+f+min(e,H());
            if(mpz_scan1(z.get_mpz_t(),n)<unsigned(n+width)) return;
        }
        replay(z,f,b,e,D);
    }
    void report(double elapsed) const {
        cout<<(cycle?"cap ":"max ")<<r<<" "<<n<<" "<<t<<" "<<best;
        for(int i=0;i<2*r-1;i++) cout<<" "<<win[i];
        cout<<" | "<<crosses<<" "<<prefixes<<" "<<tested<<" "<<hits<<" "<<sum<<" "<<sq;
        if(cycle) {
            cout<<" | "<<longest;
            for(int i=0;i<2*r-1;i++) cout<<" "<<slow[i];
        }
        cout<<" | "<<elapsed<<endl;
    }
};
// Dense directory of consecutive key intervals. Only high bits are
// indexed, neighbors of both ends are checked modulo the window.
struct Entry {U key; int x,y;};
struct Directory {
    int shift,mask;
    U mod;
    vector<int> end;
    vector<Entry> data;
    Directory(int w,vector<Entry> const &items) {
        int k=1;
        while(k<w && (1ULL<<k)<items.size()) ++k;
        shift=w-k;
        mask=(1<<k)-1;
        mod=~U(0)>>(64-w);
        end.resize(mask+2);
        for(auto h:items) ++end[bucket(h.key)];
        for(int j=1;j<=mask+1;j++) end[j]+=end[j-1];
        data.resize(items.size());
        for(auto h:items) data[--end[bucket(h.key)]]=h;
    }
    int bucket(U z) const {return int((z>>shift)&mask);}
    template<int R,class Fun>
    inline void query(U z, Fun found) const {
        U a=(z-R)&mod;
        int first=bucket(a);
        int span=min(U(mask),(((a&((U(1)<<shift)-1))+2*R)>>shift));
        for(int j=0;j<=span;j++) {
            int b=(first+j)&mask;
            for(int i=end[b];i<end[b+1];i++) {
                auto h=data[i];
                if(((h.key-a)&mod)<=2*R) found(h.x,h.y);
            }
        }
    }
};
template<int R>
struct Longer:Search {
    using Search::Search;
    int L,D,F;
    Word p{};
    template<int I> void generate(int s,int f,U z,Directory const &dir) {
        // The cumulative numbers of odds and evens are independently
        // increasing, with final sum < N. The last even total is fixed.
        int top=n-F-(R-3-I);
        for(int a=s+1;a<top;a++) {
            U v=z+bits(a,n-L+F-f);
            p[2*I]=a;
            if constexpr(I==R-3) {
                U key=v-bits(a,n-L);
                p[2*I+1]=F;
                prefixes++;
                dir.template query<R>(key,[&](int b,int e) {
                    if(a<b) match(p,b,e,D);
                });
            } else {
                for(int g=f+1;g<=F-(R-3-I);g++) {
                    p[2*I+1]=g;
                    generate<I+1>(a,g,v-bits(a,n-L+F-g),dir);
                }
            }
        }
    }
    void run() {
        terminal(0,0,0,-1);
        int maxL=min(26,63-t);
        for(L=R-2;L<=min(maxL,n-R+1);L++) {
            int cap=cutD(L);
            for(D=1;D<=cap;D++) {
                int stop=n+t+D;
                vector<Entry> right;
                for(int b=R-1;b<=stop;++b) {
                    int last=D<cap?D:max(D,stop-b);
                    for(int e=D;e<=last;++e)
                        right.push_back({bits(b,n-L-e)-bits(b,n-L),b,e});
                }
                Directory dir(t+L+D,right);
                for(F=L; F<= (L==maxL?n-R+1:L); F++)
                    generate<0>(0,0,~U(0),dir);
            }
        }
    }
};
// Triple join. Each rectangle has a common guaranteed window. Stream
// one side through a counting-sorted directory of the other side.
struct Triple:Search {
    using Search::Search;
    template<class F> void scan(bool left,int L,int D,F emit) {
        int h=H(),stop=n+t+h;
        if(left) {
            for(int a=1;a<n;a++) {
                int last=L<h ? min(h-1,n-1-a) : n-1-a;
                U base=bits(a,n-L)+1;
                for(int f=L;f<=last;f++) emit(bits(a,n-L+f)-base,a,f);
            }
        } else {
            for(int b=2;b<=stop;b++) {
                int last=D<h ? h-1 : max(h,stop-b);
                U base=bits(b,n-L);
                for(int e=D;e<=last;e++) emit(bits(b,n-L-e)-base,b,e);
            }
        }
    }
    void check(int a,int f,int b,int e) {
        if(a>=b) return;
        // A fall of d steps loses at least d-1 translated height bits.
        if(b<n+t+H() && f+e>2*b+2-t) return;
        // Refine for small-f/small-e rectangles before touching GMP.
        int l=min(H(),f), d=min(H(),e), j=n-l;
        U z=bits(a,j+f)-bits(a,j)-1+bits(b,j)-bits(b,j-e);
        if(((z+3)&(~U(0)>>(64-l-t-d)))<=6)
            match(Word{a,f},b,e,H());
    }
    void rectangle(int L,int D) {
        int w=t+L+D;
        bool idxLeft=L<H() || D==H();
        int parts=1;
        if(L==H() && D==H())
            while(U(n)*n/2 > U(parts)*50000000) parts*=2;
        int k=__builtin_ctz(unsigned(parts));
        // Disjoint shards by high query bits. Use low bits in the
        // local directory, and include entries straddling a boundary.
        auto shard=[&](U x) {return k ? int((x>>(w-k))&(parts-1)) : 0;};
        for(int j=0;j<parts;j++) {
            vector<Entry> batch;
            size_t limit=64000000;
            batch.reserve(min(limit,size_t(idxLeft && L<H() ? n*H() :
                (!idxLeft && D<H() ? (n+100)*H() : U(n)*n/(2*parts)+n))));
            auto probe=[&]() {
                if(batch.empty()) return;
                Directory dir(w-k,batch);
                scan(!idxLeft,L,D,[&](U z,int x,int y) {
                    if(shard(z)!=j) return;
                    dir.query<3>(z,[&](int i,int m) {
                        if(idxLeft) check(i,m,x,y);
                        else check(x,y,i,m);
                    });
                });
                batch.clear();
            };
            scan(idxLeft,L,D,[&](U z,int x,int y) {
                if(shard(z-3)!=j && shard(z+3)!=j) return;
                batch.push_back({z,x,y});
                if(batch.size()==limit) probe();
            });
            probe();
        }
    }
    void run() {
        terminal(0,0,0,-1);
        assert(H()>=2);
        for(int L:{1,H()}) for(int D:{1,H()}) rectangle(L,D);
    }
};
int main(int argc,char** argv) {
    assert(argc==4);
    int r=stoi(argv[1]),n=stoi(argv[2]),t=stoi(argv[3]);
    auto start=chrono::steady_clock::now();
    auto execute=[&](auto &&s) {
        s.run();
#ifdef MULTIPLICITY
        cerr<<"multiplicity "<<r<<" "<<n<<" "<<s.raw<<endl;
#endif
        s.report(chrono::duration<double>(chrono::steady_clock::now()-start).count());
    };
    if(r==4) execute(Longer<4>(r,n,max(t,1),!t));
    else if(r==5) execute(Longer<5>(r,n,max(t,1),!t));
    else if(r==3) execute(Triple(r,n,max(t,1),!t));
    else abort();
}
