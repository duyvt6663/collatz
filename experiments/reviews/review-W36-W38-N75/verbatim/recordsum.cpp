#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
U step(U x){
    if(x>(UINT64_MAX-1)/3)throw std::overflow_error("step");
    return (x&1)?(3*x+1)/2:x/2;
}
U gain(U u,int k){
    U x=u,low=UINT64_MAX;
    for(int j=0;j<k;++j){
        x=step(x);
        if(x<=u)return 0;
        low=std::min(low,x);
    }
    return low-u;
}
void add(U& sum,U term){
    if(sum>UINT64_MAX-term)throw std::overflow_error("sum");
    sum+=term;
}
int main(){
    for(int k=2;k<=29;++k){
        U B=U(1)<<k,first=0,once=0,old=0,num=0,record=0;
        U heights[64]={};
        auto pay=[&](U lo,U hi){
            for(int j=k;j<63 && (U(1)<<j)<hi;++j)
                if((U(1)<<j)>=lo)++heights[j];
        };
        std::vector<std::pair<U,U>> hits;
        for(U x=(2*B/3)|3;x<B;x+=4){
            U y=x,small=UINT64_MAX;
            for(int j=0;j<k;++j){
                y=step(y);
                small=std::min(small,y);
                if(y<=B)break;
            }
            if(small<=B)continue;
            add(first,small);pay(B,small);
            U high=small;
            y=step(x);
            int t=0;
            while(y>B){
                if(++t>2000)throw std::runtime_error("unresolved");
                if((y&3)==3){
                    U g=gain(y,k);
                    if(g){
                        U top=y+g;
                        U credit=top>high?top-high:0;
                        if(credit>g)throw std::logic_error("wrong prior high");
                        hits.emplace_back(y,credit);
                        high=std::max(top,high);
                    }
                }
                y=step(y);
            }
        }
        std::sort(hits.begin(),hits.end());
        for(size_t i=0;i<hits.size();++i){
            auto [u,c]=hits[i];
            if(i+1<hits.size() && hits[i+1].first==u)continue;
            U g=gain(u,k);
            add(old,g);
            add(once,c);pay(u+g-c,u+g);
            ++num;
            record+=c>0;
            if(k==29 && u>=B<<19)std::cerr<<u<<" "<<g<<" "<<c<<std::endl;
        }
        std::cerr<<"D "<<k;
        for(int j=k;j<63;++j){
            std::cerr<<" "<<heights[j];
            if(heights[j]==0)break;
        }
        std::cerr<<std::endl;
        std::cout<<k<<" "<<first<<" "<<old<<" "<<once<<" "<<num<<" "<<record<<std::endl;
    }
}
