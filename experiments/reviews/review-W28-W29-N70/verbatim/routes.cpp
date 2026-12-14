#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;

U advance_step(U x) {
    if (!(x&1)) return x/2;
    if (x>(UINT64_MAX-1)/3) throw std::overflow_error("step");
    return (3*x+1)/2;
}
int bits(U v){return 64-__builtin_clzll(v);}
void check_level(int k){
    const U B=U(1)<<k;
    std::vector<U> path;
    std::vector<std::vector<U>> layers(64), early(64), strict(64);
    // First possible odd jump from below B, advancing through x = 3 mod 4.
    for(U x=(2*B/3)|3; x<B; x+=4){
        if (advance_step(x)<=B) continue;
        path.clear();
        path.push_back(x);
        while(path.size()<=size_t(k) && path.back()>B/2)
            path.push_back(advance_step(path.back()));
        if(path.back()<=B/2)continue;
        bool fell=false;
        while(path.back()!=1){
            if(path.size()>10000)throw std::runtime_error("unresolved");
            path.push_back(advance_step(path.back()));
        }
        int level=k;
        for(size_t i=1;i+1<path.size();++i){
            U v=path[i];
            if(v<=B)fell=true;
            if ((v&3)!=3) continue;
            int l=bits(v);
            if (l<=level)continue;
            if (l>=64)throw std::overflow_error("level");
            if (path[i+1]<=(U(1)<<l) || i+l>=path.size()) continue;
            if (*std::min_element(path.begin()+i+1,path.begin()+i+l+1)<=(U(1)<<(l-1)))continue;
            if(l!=level+1)throw std::runtime_error("skipped level");
            layers[l-k].push_back(v);
            if(!fell){
                strict[l-k].push_back(v);
                if(i<size_t(k))early[l-k].push_back(v);
                if(k==29 && l>=43){
                    auto j=k;
                    U limit=U(1)<<bits(path[k]);
                    while(j<=int(i) && path[j]<=limit)++j;
                    std::cerr<<l<<" "<<v<<" "<<x<<" "<<path[k]<<" "
                             <<(j<=int(i)?path[j]:0)<<" "<<i<<std::endl;
                }
            }
            level=l;
        }
    }
    auto size=[](std::vector<U>& row){
        std::sort(row.begin(),row.end());
        row.erase(std::unique(row.begin(),row.end()),row.end());
        return row.size();
    };
    for(size_t h=1;h<layers.size() && !layers[h].empty();++h){
        auto r=size(layers[h]), e=size(early[h]);
        size(strict[h]);
        if(layers[h]!=strict[h])throw std::runtime_error("last exit lost a label");
        std::cout<<k<<" "<<h<<" "<<r<<" "<<e<<" "<<r-e<<std::endl;
    }
}
int main(int argc,char **argv){
    int top=argc==2?std::stoi(argv[1]):29;
    if(top<2 || top>29)return 1;
    for(int k=2;k<=top;++k)check_level(k);
}
