// Exact finite sieve, 0<=t<2^BITS.
// CASE=0: F with y=3(t+1). CASE=1: F with y=t+2.
// CASE=2: G with y=9(t+1), where G uses (3y-5)/2 on odd inputs.
// The suffix tables implement F in every case. Low residues for G
// are converted to F coordinates by multiplication by 5^(-1).
// Build: c++ -O3 -std=c++17 -pthread fifth_sieve.cpp -o fifth_sieve
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
#ifndef BITS
#define BITS 70
#endif
#ifndef FIRST
#define FIRST 48
#endif
#ifndef SECOND
#define SECOND 40
#endif
#ifndef EXTRA
#define EXTRA 16
#endif
#ifndef WORKERS
#define WORKERS 3
#endif
#ifndef CASE
#define CASE 0
#endif
static_assert(0 <= CASE && CASE <= 2);
constexpr unsigned exponent0 = CASE==0 ? 1 : CASE==1 ? 0 : 2;
constexpr U base0 = CASE==0 ? 3 : CASE==1 ? 2 : 9;
constexpr U oddSub = CASE==2 ? 5 : 1;
constexpr const char *description = CASE==0 ? "3(t+1)" : CASE==1 ? "t+2" : "9(t+1)";
constexpr int B=BITS, D=FIRST, K=SECOND, L=EXTRA, H=D+K-B;
static_assert(3<=D && D<=62 && D+2<=B && B<=80);
static_assert(3<=K && K<=40 && 5<=L && L<=16 && H>=1 && H<=22);
static_assert(K-H+2*L+8<=64 && WORKERS>=1);
constexpr U mod=U(1)<<K, mask=mod-1, buckets=U(1)<<H, span=mod/buckets;
constexpr U low=(1u<<L)-1;
static std::array<W,100> p3;
static void check(bool ok) {
    if(!ok){std::fputs("Inconclusive: failed guard\n",stderr);std::abort();}
}
static void print(W x) {
    if(x>=10) print(x/10);
    std::putchar('0'+int(x%10));
}
static U inv(U a) {
    U z=1;
    for(int i=0;i<6;i++) z*=2-a*z;
    check(z*a==1);
    return z;
}
static U ways(int n) {
    std::vector<U> v(n+3,1);
    for(int i=3;i<=n+2;i++) v[i]=v[i-1]+v[i-3];
    return v[n+2];
}

// An entry at precision k represents every start x=r+2^k q.
// Its terminal cost is k+j. Provided 2^j | b+3^e q, the endpoint is
// (b+3^e q)/2^j, with b stored only modulo 2^L.
using List=std::vector<U>;
static U pack(U r,U b,U e,U j) {
    check(r<mod && e<64 && j<=2);
    return r|((b&low)<<K)|(e<<(K+L))|(j<<(K+L+6));
}
static List suffixes() {
    std::array<List,4> ring;
    ring[0].push_back(pack(0,0,0,0));
    for(int k=1;k<=K;k++) {
        auto &out=ring[k%4];
        out.clear();
        out.reserve(ways(k));
        for(int a : {1,2}) {
            int d=2*a-1, f=a==1?3:9, c=a==1?1:0;
            if(k<d) { out.push_back(pack(0,0,a,d-k));continue; }
            U inverse=inv(f);
            for(U item:ring[(k-d)%4]) {
                U r=item&mask, e=(item>>(K+L))&63, j=item>>(K+L+6);
                U y=(((r<<d)+c)*inverse)&((U(1)<<k)-1);
                U t=(f*y-c)>>d;
                check(t>=r && ((t-r)&((U(1)<<(k-d))-1))==0);
                U b=(item>>K)+U(p3[e])*((t-r)>>(k-d));
                out.push_back(pack(y,b,e+a,j));
            }
        }
        check(out.size()==ways(k));
    }
    return std::move(ring[K%4]);
}

struct Sample { W y; unsigned n,c; };
static constexpr unsigned no_stop=255;
struct Test { unsigned char steps,cost; };
static std::array<std::array<Test,1<<L>,3> extra;
static void prepare() {
    p3[0]=1;
    for(int k=1;k<80;k++) p3[k]=3*p3[k-1];
    for(unsigned j=0;j<=2;j++) for(unsigned i=0;i<=low;i++) {
        auto &t=extra[j][i];
        if(i&((1u<<j)-1)) { t={0,0};continue; }
        U x=i>>j;
        t={0,0};
        unsigned h=L-j;
        for(;;) {
            if(t.cost>=h) { t.steps=no_stop;break; }
            if(x&1) { x=(3*x-1)/2;++t.cost; }
            else if(t.cost+3u>h) {t.steps=no_stop;break;}
            else if(!(x&7)) {
                x=9*x/8;t.cost+=3;
            } else break;
            ++t.steps;
        }
    }
}

struct Counts {
    U leaves=0,joins=0,replays=0;
    W checked=0;
    unsigned rejected_n=0,rejected_c=0;
    Sample longest{},heaviest{};
    std::vector<Sample> hits;
    void record(Sample s) {
        if(s.n>longest.n || (s.n==longest.n && s.y<longest.y)) longest=s;
        if(s.c>heaviest.c || (s.c==heaviest.c && s.y<heaviest.y)) heaviest=s;
    }
};
static constexpr unsigned report=D+K+2;
static void replay(Counts &c,W t) {
    ++c.replays;
    W y=base0+p3[exponent0]*t;
    // Three 64-bit limbs, enough for every trajectory actually observed.
    U a=U(y), b=U(y>>64), h=0;
    unsigned n=0,cost=0;
    while((a&1)||!(a&7)) {
        check(n<512 && !(h>>60));
        unsigned d=(a&1)?1:3;
        U f=d==1?3:9;
        // A one-limb offset handles a possible borrow for 3*a-5.
        constexpr W limb = W(1)<<64;
        W z=W(a)*f+limb-oddSub*(a&1), w=W(b)*f+limb+(z>>64)-1;
        h=h*f+U(w>>64)-1;
        a=(U(z)>>d)|(U(w)<<(64-d));
        b=(U(w)>>d)|(h<<(64-d));
        h>>=d;
        ++n;cost+=d;
    }
    Sample s{y,n,cost};
    c.record(s);
    if(n>=report) c.hits.push_back(s);
}

struct Search {
    std::vector<unsigned> idx, cursor;
    List pool;
    Counts c;
    U a, inverse;
    int d,append,steps;
    // Counting sort by high H bits of oddSub * 3^(-p) r, keeping only low bits in pool.
    void index(int p,const List &v) {
        a=U(p3[p])*inv(oddSub);inverse=inv(a);
        idx.assign(buckets+1,0);
        for(U x:v) ++idx[1+(((x*inverse)&mask)>>(K-H))];
        for(unsigned i=0;i<buckets;i++) idx[i+1]+=idx[i];
        check(idx[buckets]==v.size());
        cursor=idx;
        pool.resize(v.size());
        for(U x:v) {
            U u=(x*inverse)&mask;
            U e=(x>>(K+L))&63, j=x>>(K+L+6);
            U tag=(x>>K)&low;
            U data=tag|((U(p3[e])&low)<<L)|(j<<(2*L))|(e<<(2*L+2));
            pool[cursor[u>>(K-H)]++]=((u&(span-1))<<(2*L+8))|data;
        }
    }
    void join(U r,W state) {
        ++c.leaves;
        U length=U(1)<<(B-d), x=U(state)*inv(oddSub), start=(x*inverse)&mask;
        c.checked+=length;
        auto scan=[&](U bin) {
            for(unsigned i=idx[bin];i<idx[bin+1];i++) {
                U t=pool[i], u=(bin<<(K-H))+(t>>(2*L+8));
                U k=(u-start)&mask;
                if(k>=length) continue;
                ++c.joins;
                U q=(x+a*k)>>K;
                U j=(t>>(2*L))&3;
                U rem=(t+q*(t>>L))&low;
                auto result=extra[j][rem];
                unsigned limit=unsigned(steps+2*((t>>(2*L+2))&63)-(K+j)+result.steps);
                if(result.steps==no_stop || limit>=report) {
                    replay(c,r+(W(k)<<d));
                } else {
                    c.rejected_n=std::max(c.rejected_n,limit);
                    c.rejected_c=std::max(c.rejected_c,unsigned(d+K+j+result.cost));
                }
            }
        };
        U first=start>>(K-H), last=((start+length-1)&mask)>>(K-H);
        scan(first);if(first!=last) scan(last);
    }
    void prefix(int A,int Bleft,int depth,U r,W x,int p) {
        if(!A && !Bleft && !append) { join(r,x);return; }
        W m=p3[p];
        if(A) {
            U u=1^(U(x)&1);
            prefix(A-1,Bleft,depth+1,r+(u<<depth),(3*(x+m*u)-oddSub)/2,p+1);
        }
        if(Bleft || (!A && append)) {
            U u=(-U(x)*U(m))&7;
            W y=9*(x+m*u)/8;
            U rr=r+(u<<depth);
            if(Bleft) prefix(A,Bleft-1,depth+3,rr,y,p+2);
            else join(rr,y);
        }
    }
    void run(int p,const List &v) {
        bool made=false;
        for(int j=0;j<=2;j++) {
            d=D+j;append=j>0;
            int nB=d+int(exponent0)-p, nA=d-3*nB;
            if(nA<0 || nB<append) continue;
            steps=nA+nB;
            if(!made) { index(p,v); made=true; }
            prefix(nA,nB-append,0,0,base0,exponent0);
        }
    }
};
int main() {
    prepare();
    auto v=suffixes();
    std::printf("y=%s, 0<=t<2^%d; D=%d K=%d L=%d, suffixes=%zu\n",description,B,D,K,L,v.size());
    std::fflush(stdout);
    std::array<Search,WORKERS> jobs;
    std::vector<std::thread> threads;
    std::atomic<int> next{D+3};
    for(auto &job:jobs) threads.emplace_back([&job,&v,&next]{
        for(;;) {
            int p=next.fetch_sub(1);
            if(p<0) break;
            job.run(p,v);
        }
    });
    for(auto &t:threads) t.join();
    Counts sum;
    for(auto &job:jobs) {
        auto &c=job.c;
        sum.leaves+=c.leaves;sum.joins+=c.joins;sum.replays+=c.replays;
        sum.checked+=c.checked;
        sum.record(c.longest);sum.record(c.heaviest);
        sum.rejected_n=std::max(sum.rejected_n,c.rejected_n);
        sum.rejected_c=std::max(sum.rejected_c,c.rejected_c);
        sum.hits.insert(sum.hits.end(),c.hits.begin(),c.hits.end());
    }
    check(sum.leaves==ways(D));
    std::printf("Leaves %llu, covering ",(unsigned long long)sum.leaves);print(sum.checked);
    std::printf(" after prefix, %llu joins, %llu replays\n",(unsigned long long)sum.joins,
        (unsigned long long)sum.replays);
    std::printf("All stopped. Outside replays <= %u steps, <= %u cost.\n",
        std::max(report-1,sum.rejected_n),std::max(report-1,sum.rejected_c));
    auto show=[](Sample s){
        std::printf("steps=%u cost=%u y=",s.n,s.c);print(s.y);std::puts("");
    };
    std::printf("Longest replay ");show(sum.longest);
    std::printf("Highest cost replay ");show(sum.heaviest);
    std::sort(sum.hits.begin(),sum.hits.end(),[](Sample x,Sample y){return x.y<y.y;});
    for(auto s:sum.hits) show(s);
}
