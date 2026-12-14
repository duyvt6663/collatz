// Cut 46, independent signed residue and streaming calculation.
#include <algorithm>
#include <cstdlib>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

namespace {
using u64 = unsigned long long;
using wide = unsigned __int128;
using Table = std::vector<unsigned>;
constexpr int pageBits=18, F=4096, bins=(1<<pageBits)/F;
constexpr unsigned pageMask=(1<<pageBits)-1;
int n=65, boundary=46, budget=27, highBits=8, discarded=26;
u64 entry[66][66],constant;
struct Price {u64 cheap, dear, count;};
Price price[3][3*F];

// r=(m*p+sign)/2^a, with m chosen modulo 2^a. For a>64
// split m into its low a-64 bits and its upper 64 bits.
u64 digit(wide p,int a,int sign){
    wide inv=1;
    for(int i=0;i<7;++i) inv*=2-inv*p;
    assert(inv*p==1);
    wide m=sign>0?-inv:inv;
    if(a<=64){
        wide unit=wide(1)<<(64-a);
        u64 integer=u64(m*unit);
        return sign>0 ? integer+unit/p : integer-(unit+p-1)/p;
    }
    int b=a-64;
    wide bottom=m% (wide(1)<<b);
    assert((p>>(128-b))==0);
    wide numerator=bottom*p;
    numerator=sign>0?numerator+1:numerator-1;
    assert(numerator%(wide(1)<<b)==0);
    return u64(-(numerator>>b)*inv);
}
void prepare(int sign){
    wide p=1;
    for(int i=n-1;i>=0;--i){
        p*=3;
        for(int j=0;j<=i+1;++j) entry[i][j]=digit(p,2*i+3-j,sign);
    }
    constant=(u64(1)<<63)-((wide(1)<<63)+p-1)/p;
    for(int tag=0;tag<3;tag++) for(int d=31;d<=F;++d){
        int unit=1048576;
        int numerator=(tag==0?32:tag==1?24:16)*unit;
        int w=1+(numerator-1)/(d-1);
        if(w>unit) w=unit;
        price[tag][d+F]={u64(w>8192?w-8192:0),u64(w>14336?w-14336:0),1};
    }
}
using Array=std::vector<u64>;
using Buckets=std::vector<Array>;
struct Rectangle {
    Buckets x,y;
    unsigned tag;
};
using Side=std::vector<Rectangle>;
// At a chosen interior row enumerate forward to the row and backward to it.
// Neither the head nor the tail is sorted. Split each by its leading bits.
Buckets partition(const Array &a,bool negative){
    Buckets out(1<<highBits);
    for(auto z:a){
        z=negative?-z:z;
        out[z>>(64-highBits)].push_back(z & (~u64(0)>>highBits));
    }
    return out;
}
Side make(int l,int r,int start,int least,int most,u64 offset,bool negative){
    int split=l+(r-l<26?(r-l)/2:13);
    std::vector<Array> head(most+1);
    head[start].push_back(offset);
    for(int i=l;i<split;i++){
        for(int k=most;k>=start;k--){
            auto &dest=head[k];
            if(k>start) dest.insert(dest.end(),head[k-1].begin(),head[k-1].end());
            for(auto &v:dest) v+=entry[i][k];
        }
    }
    Side result;
    for(int tag=0;tag<(negative?3:1);++tag){
        std::vector<Array> tail(most+1);
        for(int q=least;q<=most;q++) if(!negative||std::max(0,q-budget+2)==tag)
            tail[q].push_back(0);
        for(int i=r-1;i>=split;i--){
            for(int k=start;k<=most;k++){
                Array &a=tail[k];
                if(k>start+i-l){ a.clear(); continue; }
                for(auto &v:a) v+=entry[i][k];
                if(k<most) for(u64 v:tail[k+1]) a.push_back(v+entry[i][k+1]);
            }
        }
        for(int k=start;k<=most;k++) if(!head[k].empty()&&!tail[k].empty())
            result.push_back({partition(head[k],negative),partition(tail[k],negative),unsigned(tag)});
    }
    return result;
}
using Band=std::vector<Table>;
// In diagonal d the two leading fields sum to d modulo the number
// of bands. The carry sends a pair to d+1. Include it exactly once.
void diagonal(const Side &s,int d,Band &here,Band &next){
    unsigned hiMask=(1u<<highBits)-1;
    unsigned num=here.size();
    for(const auto &rec:s){
        unsigned tag=rec.tag<<pageBits;
        for(unsigned j=0;j<=hiMask;++j){
            const auto &column=rec.y[(d-j)&hiMask];
            if(column.empty()) continue;
            for(u64 a:rec.x[j]) for(u64 b:column){
                unsigned q=(a+b)>>discarded;
                unsigned page=q>>pageBits;
                (page>=num?next:here)[page&(num-1)].push_back(tag|(q&pageMask));
            }
        }
    }
}
struct Ledger {
    wide countU=0,countV=0,low=0,high=0,hits=0;
    Table previous,wrapped,order;
    // Current prefix bin i uses tail bins i-1 and i. Translate by
    // one page so the preceding bin can use the same unsigned index.
    void page(const Table &u,const Table &v,bool first){
        countU+=u.size(); countV+=v.size();
        std::array<int,bins+2> end{};
        assert(v.size()+previous.size()<(1u<<30));
        end[0]=int(previous.size());
        for(auto x:v) ++end[1+(x&pageMask)/F];
        for(int i=1;i<=bins+1;++i) end[i]+=end[i-1];
        order.resize(end[bins+1]);
        for(unsigned x:previous) order[--end[0]]=x;
        for(unsigned x:v){
            unsigned y=x&pageMask;
            order[--end[1+y/F]]= (x>>pageBits)<<20 | ((1<<pageBits)+y);
        }
        for(unsigned x:u){
            int i=x/F;
            if(first && !i) wrapped.push_back(x);
            scan(x,end[i],end[i+2]);
        }
        previous.clear();
        for(int i=end[bins];i<end[bins+1];i++) previous.push_back(order[i]-(1<<pageBits));
    }
    void scan(unsigned x,int begin,int stop){
        u64 a=0,b=0,c=0;
        for(int i=begin;i<stop;++i){
            unsigned z=order[i];
            auto val=price[z>>20][F+(1<<pageBits)+x-(z%1048576)];
            a+=val.cheap; b+=val.dear; c+=val.count;
        }
        low+=a; high+=b; hits+=c;
    }
    void finish(){
        order=previous;
        for(unsigned x:wrapped) scan(x,0,int(order.size()));
    }
};
struct Stripe {
    int j,k;
    Ledger ledger;
    void solve(){
        bool finalOne=(j+k!=boundary);
        Side left=make(0,j-finalOne,0,k-finalOne,k-finalOne,
                       constant+(finalOne?entry[j-1][k]:0),false);
        Side right=make(j,n,k,k,budget,0,true);
        int m=1<<(64-discarded-highBits-pageBits);
        Band u(m),v(m),uc(m),vc(m);
        int last=(1<<highBits)-1;
        diagonal(left,last,uc,u);
        diagonal(right,last,vc,v);
        for(int d=0;d<=last;d++){
            for(auto &p:uc) p.clear();
            for(auto &p:vc) p.clear();
            diagonal(left,d,u,uc);
            diagonal(right,d,v,vc);
            for(int i=0;i<m;i++) ledger.page(u[i],v[i],!i&&!d);
            u.swap(uc); v.swap(vc);
        }
        ledger.finish();
        auto &s=ledger;
        assert(((s.countU|s.countV|s.low|s.high|s.hits)>>64)==0);
        printf("%d %d %llu %llu %llu %llu %llu\n",j,k,u64(s.countU),u64(s.countV),
               u64(s.low),u64(s.high),u64(s.hits));
        fflush(stdout);
    }
};
}
int main(int argc,char **argv){
    if(argc>1 && argv[1][0]!='t'){
        n=16; budget=7; boundary=10; highBits=2; discarded=44;
    }
    prepare(argc>1&&argv[1][0]=='-'?-1:1);
    if(argc>1 && argv[1][0]=='t'){
        printf("%llu\n",constant);
        for(int i=0;i<n;++i) for(int k=0;k<=i+1;++k) printf("%llu\n",entry[i][k]);
        return 0;
    }
    if(argc==3){
        u64 displacement=u64(std::atoi(argv[2]))<<discarded;
        for(auto &x:entry[0]) x+=displacement;
        for(auto &x:entry[n-1]) x-=displacement;
    }
    std::vector<Stripe> jobs;
    for(int j=1;j<=boundary;j++){
        int k=boundary-j;
        if(k<=budget && k<=j) jobs.push_back({j,k,{}});
        if(k+1<=budget && k+1<=j) jobs.push_back({j,k+1,{}});
    }
    auto go=[&](unsigned i){for(;i<jobs.size();i+=4) jobs[i].solve();};
    std::thread a(go,1),b(go,2),c(go,3);
    go(0);a.join();b.join();c.join();
    wide words=0,x=0,y=0,h=0;
    for(auto &task:jobs){
        auto &s=task.ledger;
        words+=s.countU*s.countV; x+=s.low; y+=s.high; h+=s.hits;
    }
    assert(((words|x|y|h)>>64)==0);
    printf("sum %llu %llu %llu %llu\n",u64(words),u64(x),u64(y),u64(h));
}
