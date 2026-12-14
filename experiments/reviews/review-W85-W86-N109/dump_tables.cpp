// Referee: author fast.cpp prepare() verbatim, then dump small[k][r] and table[].
#include <algorithm>
#include <atomic>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using U=unsigned __int128;
using L=uint64_t;
constexpr L Q=1ULL<<30, C=2075, T=5488, SCALE=10000;
constexpr U B=U(C)<<60;
constexpr int H=72,K=8,SPLIT=17;
struct Info{L factor;int child[2];};
Info table[6561];
L small[K+1][6561];
U power[H+2];
L rat[H+1][H+1];
struct Prefix{int j,k,l;U r,v;L sum,lo,hi;};
vector<Prefix> jobs;
atomic<int> nextjob{0};
void prepare(){
    power[0]=1;
    for(int k=1;k<=H+1;k++)power[k]=3*power[k-1];
    for(int j=0;j<=H;j++)for(int k=0;k<=j;k++)
        rat[j][k]=min<U>(4*Q,(U(Q)<<j)/power[k]);
    vector<L> f(1,Q);
    small[0][0]=Q;
    for(int k=1;k<=K;k++){
        L m=power[k];
        vector<L> g(m,Q);
        for(L y=1;y<m;y++)for(int t=1;t<=2*k;t++){
            L z=y<<t;
            if(z%3==1)g[y]=max(g[y],(3*f[((z-1)/3)%(m/3)])>>t);
        }
        f.swap(g);
        copy(f.begin(),f.end(),small[k]);
    }
    int m=power[K];
    for(int i=0;i<m;i++){
        int w=(i+(i%2?m:0))/2;
        table[i]={f[i],{w,(3*w+(m+1)/2)%m}};
    }
}

int main(){
    prepare();
    for(int k=0;k<=8;k++)for(int i=0;i<int(power[k]);i++)cout<<k<<" "<<i<<" "<<small[k][i]<<"\n";
}
