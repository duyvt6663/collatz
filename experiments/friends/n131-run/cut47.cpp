// Independent cut 47. All half sums are computed in Z/(2^64).
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using namespace std;
using Word=uint64_t;
using Big=__uint128_t;
using List=vector<Word>;
constexpr int block=1<<20, bin=2048, pieces=block/bin;
int length47=65, target=47, limit47=27, shift47=26, nslices=128, nblocks=2048;
Word fraction47[66][66], offset47;

Word choose47(int m,int r){
    Big c=1;
    for(int i=1;i<=r;i++) c=c*(m-i+1)/i;
    return c;
}
// Cancel 3^i before finding the numerator. Extract 4 base-65536 digits.
Word scale47(Big a,Big b){
    Word v=0;
    for(int i=0;i<4;i++){
        a<<=16;
        v=(v<<16)+a/b;
        a%=b;
    }
    return v;
}
void setup47(int sign){
    Big den=1;
    for(int i=0;i<length47;i++) den*=3;
    offset47=scale47(den/2,den);
    for(int i=0;i<length47;i++,den/=3){
        for(int k=0;k<=i+1;k++){
            Big a=sign>0?1:den-1;
            for(int t=0;t<2*i+3-k;t++) a=a%2?(a+den)>>1:a>>1;
            fraction47[i][k]=scale47(a,den);
        }
    }
}
// Generate subwords of a prescribed weight, choosing the positions of ones.
void pick47(List &out,int i,int end,int k,int ones,Word sum){
    if(!ones){
        while(i<end) sum+=fraction47[i++][k];
        out.push_back(sum);
        return;
    }
    for(;i<=end-ones;i++){
        pick47(out,i+1,end,k+1,ones-1,sum+fraction47[i][k+1]);
        sum+=fraction47[i][k];
    }
}
struct Product47 { List small, large[3]; };
using Products=vector<Product47>;
Products build47(int j,int k,bool prefix){
    bool forced=j+k>target;
    int begin=prefix?0:j, end=prefix?j-int(forced):length47;
    int prev=prefix?0:k;
    int mid=begin+min(14,(end-begin+1)/2);
    Products res;
    for(int r=0;r<=mid-begin;r++){
        int after=prev+r;
        int low=prefix?k-int(forced):after, high=prefix?low:limit47;
        if(after>high||after+end-mid<low) continue;
        auto &p=res.emplace_back();
        pick47(p.small,begin,mid,prev,r,prefix?offset47:0);
        for(int q=max(low,after);q<=high;q++){
            auto &lst=p.large[prefix?0:max(0,q-limit47+2)];
            pick47(lst,mid,end,after,q-after,prefix&&forced?fraction47[j-1][k]:0);
        }
        // Query key floor(~U/D) = -1-floor(U/D). Candidate key
        // floor((S-1)/D) = ceil(S/D)-1. Difference is exactly e mod K.
        for(auto &x:p.small) x=prefix?~x:x-1;
        for(auto &lst:p.large){
            if(prefix) for(auto &y:lst) y=0-y;
            sort(lst.begin(),lst.end());
        }
    }
    return res;
}
using Pages=vector<vector<int>>;
Word emit47(const Products &pr,Pages &pages,Word base,bool extend){
    for(auto &p:pages) p.clear();
    Word used=0, limit=Word(nblocks)*block;
    Word width=limit+(extend?4096:0);
    for(auto &pair:pr) for(int d=0;d<3;d++){
        auto &v=pair.large[d];
        if(v.empty()) continue;
        for(Word x:pair.small){
            Word start=base-x;
            auto it=lower_bound(v.begin(),v.end(),start);
            auto send=[&](Word y){
                Word distance=(y-start)>>shift47;
                if(distance>=width) return false;
                used+=distance<limit;
                pages[distance/block].push_back(int(distance%block)+d*block);
                return true;
            };
            auto p=it;
            while(p!=v.end() && send(*p)) ++p;
            if(p==v.end()) for(p=v.begin();p!=it && send(*p);++p){}
            // In the one-slice test, duplicate the first 4096 candidates.
            if(nslices==1 && extend){
                for(Word y:v){
                    Word z=(y-start)>>shift47;
                    if(z<4096) pages[nblocks].push_back(int(z)+d*block);
                }
            }
        }
    }
    return used;
}
struct Counts47 {
    Word hist[3][4*bin]={};
    Big total[2]={};
    Word visits=0;
    void join(const Pages &qs,const Pages &cs){
        vector<int> sorted;
        for(int b=0;b<nblocks;b++){
            if(qs[b].empty()) continue;
            array<int,pieces+3> idx{};
            for(int z:cs[b]) ++idx[(z%block)/bin];
            for(int i=1;i<pieces;i++) idx[i]+=idx[i-1];
            sorted.resize(cs[b].size());
            for(int z:cs[b]) sorted[--idx[(z%block)/bin]]=z;
            for(int ext=0;ext<2;ext++){
                idx[pieces+ext]=int(sorted.size());
                for(int z:cs[b+1]) if((z%block)/bin==ext) sorted.push_back(z+4*block);
            }
            idx[pieces+2]=int(sorted.size());
            for(int q:qs[b]){
                int h=q/bin;
                for(int a=idx[h];a<idx[h+3];a++){
                    int val=sorted[a];
                    int diff=val%block+(val/(4*block))*block-q;
                    ++hist[(val/block)%4][bin+diff];
                }
            }
        }
    }
    void price(){
        for(int d=0;d<3;d++) for(int e=31;e<=4096;e++){
            Word f=hist[d][bin+e];
            visits+=f;
            int fee=min(1<<20,(((32-8*d)<<20)+e-2)/(e-1));
            total[0]+=Big(f)*max(0,fee-8192);
            total[1]+=Big(f)*max(0,fee-14336);
        }
    }
};
struct Group47 {
    int j,k;
    Word nleft=0,nright=0,events=0,cost1=0,cost2=0;
    void compute(){
        auto u=build47(j,k,true), s=build47(j,k,false);
        Counts47 tally;
        Pages qs(nblocks+1),cs(nblocks+1);
        for(int a=0;a<nslices;a++){
            Word start=(Word(a)*nblocks*block)<<shift47;
            nleft+=emit47(u,qs,start,false);
            nright+=emit47(s,cs,start,true);
            tally.join(qs,cs);
        }
        tally.price();
        int extra=j+k-target;
        assert(nleft==choose47(j-extra,k-extra));
        Word check=0;
        for(int i=0;i<=min(length47-j,limit47-k);i++) check+=choose47(length47-j,i);
        assert(nright==check);
        assert((tally.total[0]>>64)==0 && (tally.total[1]>>64)==0);
        cost1=tally.total[0]; cost2=tally.total[1]; events=tally.visits;
        printf("%d %d %llu %llu %llu %llu %llu\n",j,k,nleft,nright,cost1,cost2,events);
        fflush(stdout);
    }
};
int main(int argc,char**argv){
    int sign=1;
    if(argc>1 && argv[1][0]!='t'){
        sign=argv[1][0]=='-'?-1:1;
        length47=16; target=11; limit47=7; shift47=44; nslices=nblocks=1;
    }
    setup47(sign);
    if(argc>1 && argv[1][0]=='t'){
        printf("%llu\n",offset47);
        for(int i=0;i<65;i++) for(int k=0;k<=i+1;k++) printf("%llu\n",fraction47[i][k]);
        return 0;
    }
    if(argc==3){ // Identical translation of the two grid coordinates
        Word rotation=Word(atoi(argv[2]))<<shift47;
        offset47+=rotation;
        for(auto &value:fraction47[length47-1]) value-=rotation;
    }
    vector<Group47> jobs;
    for(int k=0;k<=limit47;k++) for(int over=0;over<=min(1,k);over++){
        int j=target+over-k;
        if(j>=k && j<=length47) jobs.push_back({j,k});
    }
    atomic<unsigned> next{0};
    auto work=[&](){
        for(unsigned i;(i=next++)<jobs.size();) jobs[i].compute();
    };
    thread t1(work),t2(work),t3(work);
    work(); t1.join(); t2.join(); t3.join();
    Big cnt=0,one=0,two=0,hits=0;
    for(auto &g:jobs){
        cnt+=Big(g.nleft)*g.nright; one+=g.cost1; two+=g.cost2; hits+=g.events;
    }
    assert(((cnt|one|two|hits)>>64)==0);
    printf("sum %llu %llu %llu %llu\n",Word(cnt),Word(one),Word(two),Word(hits));
}
