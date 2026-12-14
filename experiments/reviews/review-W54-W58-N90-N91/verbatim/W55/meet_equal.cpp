#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using I=int64_t;
struct Row {I end; int z,n;};
I power[32],live[32],matches[32],family[32];
std::vector<Row> group;
int cap;
// Enumerate the passing prefixes with a fixed final number of odd inputs.
void grow(int n,int a,int goal,I z,I end){
    if(n+goal-a>cap || a>goal || (power[a]<=(I(1)<<n) && n>0))return;
    if(a==goal)group.push_back({end,int(z),n});
    if(n==cap)return;
    for(int bit=0;bit<2;++bit){
        I u=end+bit*power[a];
        grow(n+1,a+(u&1),goal,z+(I(bit)<<n),u&1?(3*u+1)/2:u/2);
    }
}
int main(int argc,char** argv){
    if(argc!=2 || (cap=std::atoi(argv[1]))<3 || cap>31)return 1;
    power[0]=1;
    for(int a=1;a<=31;a++)power[a]=3*power[a-1];
    for(int a=1;a<=cap;a++){
        group.clear();
        grow(0,0,a,0,0);
        I mod=power[a];
        std::sort(group.begin(),group.end(),[mod](Row u,Row v){
            if(u.end%mod!=v.end%mod)return u.end%mod<v.end%mod;
            return u.n<v.n;
        });
        size_t lo=0;
        for(size_t i=0;i<group.size();++i){
            auto w=group[i];
            ++live[w.n];
            if(group[lo].end%mod!=w.end%mod)lo=i;
            for(size_t j=lo;j<i && group[j].n<w.n;++j){
                auto v=group[j];
                I y=v.z+((w.end-v.end)/mod)*(I(1)<<v.n);
                if(y<=0 || y>=w.z)continue;
                ++matches[w.n];
                if(w.z%8==3 && ++family[w.n]==1)
                    std::cerr<<"witness "<<w.n<<" "<<w.z<<" "<<v.n<<" "<<y<<" "<<a<<" "<<w.end<<"\n";
                break;
            }
        }
    }
    for(int n=3;n<=cap;n++)
        std::cout<<n<<" "<<live[n]<<" "<<matches[n]<<" "<<family[n]<<"\n";
}
