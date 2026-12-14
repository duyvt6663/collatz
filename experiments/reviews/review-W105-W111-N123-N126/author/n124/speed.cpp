#include <iostream>
#include <cassert>
#include <cstdio>
#include <string>
#include <cstdint>
#include <algorithm>
using namespace std;
using U=unsigned __int128;
constexpr int K=12,M=531441;
int cost[K+1][M],power[K+1];
void init(){
    power[0]=1;
    for(int k=1;k<=K;k++){
        int p=power[k-1];power[k]=3*p;
        for(int x=0;x<3*p;x++){
            int best=100;
            for(int t=1;t<=18;t++){
                uint64_t v=uint64_t(x)<<t;
                if(v%3==1)best=min(best,t+cost[k-1][(v/3)%p]);
            }
            cost[k][x]=min(best,19+k-1);
        }
    }
}
// Exact existence of k odd predecessors within the allowed budget.
bool route(U x,int k,int left){
    if(!k)return true;
    if(k>left||x%3==0)return false;
    int j=min(k,K);
    if(cost[j][int(x%power[j])]+k-j>left)return false;
    if(k<=K&&left<=18+k-1)return true;
    for(int t=3-x%3;t+k-1<=left;t+=2){
        assert(x<=(~U(0)>>t));
        if(route((x<<t)/3,k-1,left-t))return true;
    }
    return false;
}
bool win(string g){
    U m=1,x=0;
    int sum=0;
    for(char c:g){
        int t=c-'0';sum+=t;
        m*=3;x=3*x+1;
        for(int j=0;j<t;j++)x=(x+(x%2)*m)/2;
        x%=m;
    }
    // At most 82 tested steps, ignore surplus with a final pure doubling.
    return route(x,g.size(),min(82,sum-1));
}
int main(int argc,char**argv){
    init();
    if(argc==2){printf("%d\n",win(argv[1]));return 0;}
    string g;
    while(cin>>g)cout<<win(g)<<'\n';
}

