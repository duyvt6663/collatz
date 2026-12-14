#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
using U=unsigned __int128;
using L=uint64_t;
constexpr L Q=1ULL<<22;
constexpr int M=6561;
L f[9][M],rat[82][82],vis[82];
int m[9];
U po[82];
int bits;
constexpr L R=600;
int child[M][2];
U low,high;
void prep(){
    m[0]=1;f[0][0]=Q;
    for(int k=1;k<=8;k++){
        m[k]=3*m[k-1];
        for(int y=0;y<m[k];y++){
            f[k][y]=Q;
            for(int t=1;t<=2*k;t++){
                int z=y<<t;
                if(z%3==1)f[k][y]=max(f[k][y],(3*f[k-1][((z-1)/3)%m[k-1]])>>t);
            }
        }
    }
    for(int y=0;y<M;y++){
        child[y][0]=(y+(y%2?M:0))/2;
        child[y][1]=(3*child[y][0]+(M+1)/2)%M;
    }
    po[0]=1;
    for(int k=1;k<=bits;k++)po[k]=3*po[k-1];
    for(int j=0;j<=bits;j++)for(int k=0;k<=j;k++){
        if(po[k]*100>(U(R)<<j))continue;
        rat[j][k]=(po[k]*Q>>j)+2;
    }
}
#include <vector>
#include <atomic>
#include <thread>
struct State{int j,k,l;U r,v;};
vector<State> jobs;
atomic<int> nextid{0};
constexpr int endstep=150;
struct Count{
    L nodes=0,leaves=0,passing[endstep+1]={};
    int best=0;
    U example=0;
    int maxdrop=0;
    void check_drop(U x,U y){
        for(int n=82;n<=1053;n++){
            if(y>(~U(0)-1)/3)abort();
            y=(y&1)?(3*y+1)>>1:y>>1;
            if(y<x){maxdrop=max(maxdrop,n);return;}
        }
        abort();
    }
    void finish(U x,U y,int j){
        if(x<low||x>=high)return;
        ++leaves;
        for(;;){
            if(y<x||y>6*x)return;
            if(bits==76 && U(f[8][int(y%M)])*x>Q*y)return;
            if(bits==76 && j==81)check_drop(x,y);
            ++passing[j];
            if(j>best || (j==best && x<example)){best=j;example=x;}
            if(j==endstep)return;
            y=(y&1)?(3*y+1)>>1:y>>1;
            ++j;
        }
    }
    void visit(int j,int k,int l,U r,U v,bool queue=false){
        if(bits!=76){
            if(j==bits){U y=r;for(int i=0;i<bits;i++)y=(y&1)?(3*y+1)>>1:y>>1;if(y!=v)abort();finish(r,r,0);return;}
        }else{
            L a=rat[j][k];
            if(a<Q)return;
            L need=k>=8?f[8][l]:f[k][int(v%m[k])];
            if(a<need)return;
            if(j==bits){finish(r,v,j);return;}
            if(queue && j==24){jobs.push_back({j,k,l,r,v});return;}
        }
        ++nodes;
        int b=v&1;
        U e=(v+(b?po[k]:0))>>1;
        U o=(3*(v+(b?0:po[k]))+1)>>1;
        visit(j+1,k,k>=8?child[l][0]:0,r+(U(b)<<j),e,queue);
        visit(j+1,k+1,k>=8?child[l][1]:(k==7?int(o%M):0),r+(U(!b)<<j),o,queue);
    }
    void worker(){
        for(;;){
            int id=nextid++;
            if(id>=int(jobs.size()))return;
            if(id%250==0)fprintf(stderr,"%d/%zu\n",id,jobs.size());
            auto p=jobs[id];
            visit(p.j,p.k,p.l,p.r,p.v);
        }
    }
};
int main(int argc,char**argv){
    bits=argc==2?atoi(argv[1]):76;
    if(bits!=76 && (bits<5||bits>22))return 2;
    low=bits==76?U(2075)<<60:U(1)<<(bits-4);
    high=low*16;
    prep();
    Count total;
    total.visit(0,0,0,0,0,true);
    if(bits==76){
        if(jobs.empty())return 2;
        vector<Count> workers(3);
        vector<thread> pool;
        for(auto &w:workers)pool.emplace_back(&Count::worker,&w);
        for(auto &t:pool)t.join();
        for(auto &w:workers){
            total.maxdrop=max(total.maxdrop,w.maxdrop);
            total.nodes+=w.nodes;
            total.leaves+=w.leaves;
            for(int j=0;j<=endstep;j++)total.passing[j]+=w.passing[j];
            if(w.best>total.best || (w.best==total.best && w.example<total.example)){
                total.best=w.best;total.example=w.example;
            }
        }
    }
    using P=unsigned long long;
    printf("best %d nodes %llu leaves %llu example %llu * 2^64 + %llu\n",
        total.best,P(total.nodes),P(total.leaves),P(total.example>>64),P(total.example));
    for(int j=bits;j<=endstep;j++)printf("%d %llu\n",j,P(total.passing[j]));
    printf("latest drop %d\n",total.maxdrop);
    if(bits==76 && total.passing[81]!=199512264)return 3;
    return total.passing[endstep]!=0;
}
