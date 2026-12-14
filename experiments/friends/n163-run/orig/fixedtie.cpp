#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
using I = uint64_t;
using W = __uint128_t;
constexpr int D=10, K=27, workers=4;
constexpr I end1=139105294994ULL, end2=184775702690ULL;
constexpr I cap=101157272576ULL;
constexpr I base1=76154559483ULL,base2=101157272571ULL;
struct Block { I mul, add, flag; };
std::array<Block,1<<D> tab;
W step(W x) {
    assert(x<(W(1)<<125));
    return (x&1)?(3*x+1)/2:x/2;
}
void setup(){
    for(I r=0;r<tab.size();++r) {
        I x=r,p=1,flag=0;
        for(int j=1;j<=D;++j){
            if(x&1)p*=3;
            x=step(x);
            I den=p<<(D-j);
            if((end1-x)%den==0 || (end2-x)%den==0)flag=1;
        }
        tab[r]={p,x,flag};
    }
}
struct Stats {I words=0, seeds=0, blocks=0,hits=0;};
std::array<Stats,workers> stats;
void visit(I r,I power,I value,Stats& st){
    ++st.words;
    for(I seed=r,x=value;seed<=cap;seed+=I(1)<<K,x+=power){
        ++st.seeds;
        W u=x;
        for(int j=K;u>seed;j+=D){
            assert(j<4000);
            ++st.blocks;
            const auto &b=tab[I(u)&(tab.size()-1)];
            if(b.flag){
                W y=u;
                for(int i=1;i<=D;++i){
                    y=step(y);
                    if(y==end1 || y==end2){
                        I base=y==end1?base1:base2;
                        std::printf("hit %llu %d %llu\n",(unsigned long long)seed,j+i,(unsigned long long)y);
                        ++st.hits;
                        assert((seed==base || seed==base+4) && j+i==34);
                    }
                }
            }
            assert(u<(W(1)<<110));
            u=(u>>D)*b.mul+b.add;
        }
    }
}
void split(I r,I p,I v,int j,Stats &st){
    if(j==K){visit(r,p,v,st);return;}
    for(I c=0;c<2;++c){
        I x=v+c*p;
        I a=(x&1)?3*p:p;
        if(a>(I(2)<<j))split(r+(c<<j),a,step(x),j+1,st);
    }
}
void run(int id){
    Stats st;
    for(I r=4*id+3;r<1024;r+=4*workers){
        I x=r,p=1;
        bool ok=true;
        for(int j=1;j<=10;++j){
            if(x&1)p*=3;
            x=step(x);
            if(p<=(I(1)<<j))ok=false;
        }
        if(ok)split(r,p,x,10,st);
    }
    stats[id]=st;
}
int main(){
    setup();
    std::array<std::thread,workers> th;
    for(int i=0;i<workers;++i)th[i]=std::thread(run,i);
    Stats total;
    for(int i=0;i<workers;++i){
        th[i].join();
        const auto &s=stats[i];
        total.words+=s.words;total.seeds+=s.seeds;total.blocks+=s.blocks;total.hits+=s.hits;
    }
    for(auto z:{total.words,total.seeds,total.blocks,total.hits})std::printf("%llu ",(unsigned long long)z);
    std::puts("");
    assert(total.hits==4);
}

