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
#ifndef STRIDE
#define STRIDE 1
#endif
#ifndef OFFSET
#define OFFSET 0
#endif
using U=unsigned __int128;
using L=uint64_t;
constexpr L Q=1ULL<<26, C=25250, T=570, SCALE=1000;
constexpr U B=U(C)<<60;
constexpr int H=76,K=8,SPLIT=22;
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
#include <mutex>
mutex outm;
static void pu(U x){char b[50];int n=0;if(!x){cout<<0;return;}while(x){b[n++]=char(48+int(x%10));x/=10;}while(n)cout<<b[--n];}
static void report(U x,int j0,int k0,int k,int j,int why){lock_guard<mutex> g(outm);cout<<"S ";pu(x);cout<<" "<<j0<<" "<<k0<<" "<<k<<" "<<j<<" "<<why<<"\n";}
struct Worker{
    L nodes=0,exact=0,fail=0,maxlen=0;
    void finish(U x,U y,L sum,int k,int j){
        exact++;
        bool pr=(exact%4099==0); int j0=j,k0=k;
        L xlow=x>>34;
        for(;j<220;j++){
            if(y<B){if(pr)report(x,j0,k0,k,j,0);return;}
            if(y&1){
                // Upper bound for x/y in units of 1/Q using high bits only.
                L a=xlow+1,b=y>>34;
                if(y>>98)b=~L(0);
                L p=U(a)*Q/b+1;
                sum+=p;
                k++;
                maxlen=max(maxlen,L(k));
                if(sum*SCALE*C<=xlow*T*k){if(pr)report(x,j0,k0,k,j,1);return;}
                if(y>(~U(0)-1)/3)break;
                y=(3*y+1)>>1;
            }else y>>=1;
        }
        abort();
    }
    void visit(int j,int k,int l,U r,U v,L sum,L lo,L hi){
        ++nodes;
        L p=rat[j][k];
        if(p>=3*Q)return;
        L factor=k>=K?table[l].factor:small[k][int(v%power[k])];
        L bound=(U(p)*factor)>>26;
        if(bound>0)lo=max(lo,C*(bound-1));
        if(lo>hi)return;
        if(j>=43){
            L mod=1ULL<<(j-34);
            L a=lo+(((L(r>>34))-lo)&(mod-1));
            if(a>hi)return;
            if(a+mod>hi){
                U x=(U(a)<<34)|(r&((U(1)<<34)-1));
                U y=v+(x>>j)*power[k];
                finish(x,y,sum,k,j);
                return;
            }
        }
        if(j==H){abort();}
        if(j==SPLIT&&nextjob.load(memory_order_relaxed)==0){
            jobs.push_back({j,k,l,r,v,sum,lo,hi});return;
        }
        L z=sum+p+1;
        int b=v&1;
        U u=v+(b?0:power[k]),w=v+(b?power[k]:0);
        if(z*SCALE*C>=lo*T*(k+1)){
            L up=min(hi,z*SCALE*C/(T*(k+1)));
            U odd=(3*u+1)>>1;
            int ol=k>=K?table[l].child[1]:int(odd%6561);
            maxlen=max(maxlen,L(k+1));
            visit(j+1,k+1,ol,r+(U(!b)<<j),odd,z,lo,up);
        }
        if(j){
            int el=k>=K?table[l].child[0]:0;
            visit(j+1,k,el,r+(U(b)<<j),w>>1,sum,lo,hi);
        }
    }
    void run(){
        while(true){
            int id=nextjob.fetch_add(1)-1;
            if(id>=int(jobs.size()))break;
            if(id%STRIDE!=OFFSET)continue;
            auto p=jobs[id];
            visit(p.j,p.k,p.l,p.r,p.v,p.sum,p.lo,p.hi);
        }
    }
};
int main(int argc,char**argv){
    prepare();
    Worker root;
    root.visit(0,0,0,0,0,0,C*Q,C*Q*SCALE/T);
    int n=argc>1?atoi(argv[1]):3;
    if(n<1 || n>14)return 2;
    vector<Worker> pool(n);
    vector<thread> threads;
    nextjob=1;
    for(auto &w:pool)threads.emplace_back(&Worker::run,&w);
    for(auto &t:threads)t.join();
    for(auto &w:pool){
        root.nodes+=w.nodes;
        root.fail+=w.fail;
        root.exact+=w.exact;
        root.maxlen=max(root.maxlen,w.maxlen);
    }
    cout<<"jobs "<<jobs.size()<<" stride "<<STRIDE<<" offset "<<OFFSET<<" nodes "<<root.nodes-jobs.size()<<" exact "<<root.exact<<" max odds "<<root.maxlen<<" unresolved "<<root.fail<<endl;
    return root.fail!=0;
}
