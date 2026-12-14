// Exact integer counter. See DRAFT.md for the scaling and the two pruning rules.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <cstdint>
#include <vector>
#include <iostream>
#include <cassert>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int B=40, M=128;
int n,T,b,sl,top,S,F,pivot;
int f[M],cost[M][M],phi[M],max_h[M],minimum[M][M];
U lo,hi,width,term[M][M];
struct Node{U r;int c,h;};
vector<Node> L[M],R[M];
// Consume prices (with a constant bias b) until the first pivot crossing.
// The stored prefix includes the crossing symbol.
void left(int i,int h,int c,U r){
    c+=cost[i][h]+b;
    if(c-b*(i+1)+minimum[i][h]>=T)return;
    r+=term[i][h];
    if(c>=pivot){
        assert(i<n);
        L[i].push_back({r,c,h});
        return;
    }
    for(int H=0;H<=h+f[i+1]-f[i]-1;++H)left(i+1,H,c,r);
}
int minleft[M][M];
// Start at a fixed terminal height. Each suffix can serve one split index.
// minleft gives the cheapest prefix compatible with the next height.
void right(int i,int h,int c,U r){
    c+=cost[i][h]+b;
    if(c>=T+(n+1)*b-pivot || c-b*(n-i+1)+minleft[i][h]>=T)return;
    if(i<n)r+=term[i][h];
    if(i==0)return;
    if((i*(b+S)+T)>=pivot)R[i-1].push_back({r,c,h});
    for(int H=max(0,h+1+f[i-1]-f[i]);H<=max_h[i-1];++H){
        if(c-b*(n-i+1)+cost[i-1][H]+minleft[i-1][H]>=T)break;
        right(i-1,H,c,r);
    }
}
// Indices in the left table are the crossing cost excess, height, residue.
constexpr int K=3;
int bits, step, rows;
W deficit;
void join(int i,int H){
    if(L[i].empty()||R[i].empty())return;
    assert(L[i].size() < (U(1)<<32));
    int shift=B-bits, N=1<<max(0,bits-H);
    int stride=(N+1)*(K+1);
    static vector<U> buf;
    buf.assign(stride*(rows+2),0);
    U *a=buf.data();
    for(auto x:L[i]){
        int t=(x.c-pivot)/step;
        assert(t>=0 && t<rows);
        a[(t+1)*stride+min(K,x.h)*(N+1)+((x.r>>shift)&(N-1))+1]++;
    }
    // Integrate in height, residue and twice in price.
    for(int t=1;t<=rows+1;t++){
        U* row=a+t*stride;
        for(int h=K-1;h>=0;h--){
            U* z=row+h*(N+1);
            for(int j=1;j<=N;j++)z[j]+=z[j+N+1];
        }
        for(int h=0;h<=K;h++){
            U* z=row+h*(N+1);
            for(int j=1;j<=N;j++)z[j]+=z[j-1];
        }
        if(t>1)for(int j=0;j<stride;j++)row[j]+=2*row[j-stride]-row[j-2*stride];
    }
    for(auto y:R[i]){
        int h=min(K,max(0,y.h+1+f[i]-f[i+1]));
        int t=(T+(n+1)*b-pivot-y.c+step-1)/step;
        assert(t>0 && t<4096);
        // x + left + right is 0 modulo 2^(B-H), allowing n units of rounding.
        // r(left) is rounded down to a bucket. For a fixed right, each bucket
        // whose closed range can intersect the target gets one slot per turn.
        int bits_here=min(B-H,shift);
        U start=U(0)-hi-y.r-n;
        U first=start>>bits_here;
        U len=1+(((start&((U(1)<<bits_here)-1))+hi-lo+n)>>bits_here);
        U j=first&(N-1),k=(j+len)&(N-1),turns=(j+len)/N;
        assert(turns<(U(1)<<18));
        auto get=[&](int z){
            const U *v=a+z*stride+h*(N+1);
            return v[k]-v[j]+turns*v[N];
        };
        U val=get(min(t,rows));
        if(t>rows)val+=(t-rows)*(get(rows+1)-val);
        deficit+=W(val)*step;
    }
}
int main(int argc,char** argv){
    cin>>n>>T>>b>>sl>>top>>S;
    assert(cin && n>=1 && n<=60 && T>0 && b>0 && sl>0 && S==4096);
    assert(top==(T-1)/sl);
    pivot=(T+(n+1)*b)/2;
    assert(n*b>T && (n+1)*S/4>=T && sl<=S/4 && n+top<M);
    for(int h=0;h<M;++h)phi[h]=min(T,sl*h);
    for(int cell=0;cell<=n;cell++){
        cin>>F>>lo>>hi>>width;
        W inv=1;
        for(int j=0;j<7;j++)inv*=2-3*inv;
        W r=1;
        for(int i=0;i<=n;++i){
            cin>>f[i];r*=inv;
            assert(!i ? !f[i] : (f[i]-f[i-1]==1 || f[i]-f[i-1]==2));
            max_h[i]=top+f[i]-i;
            for(int h=0;h<16;h++)cin>>cost[i][h];
            for(int h=16;h<M;h++)cost[i][h]=cost[i][15];
            assert(cost[i][0]==0 && cost[i][1]>=S/4 && cost[i][15]<=S);
            assert(is_sorted(cost[i],cost[i]+16));
            for(int h=0;h<=max_h[i];++h){
                int shift=F+1-B-f[i]+h;
                assert(shift+B<=128 && shift>=-B);
                term[i][h]=shift>=0?U(r>>shift):U(r)<<(-shift);
                int prev=i?max(0,h+1+f[i-1]-f[i]):0;
                minleft[i][h]=i?minleft[i-1][prev]+cost[i-1][prev]:phi[h];
            }
        }
        assert(cin && f[0]==0 && F==f[n] && B>1);
        for(int i=n;i>=0;i--)for(int h=0;h<=max_h[i];h++){
            int v=-phi[h];
            if(i<n){
                v=1<<28;
                for(int H=0;H<h+f[i+1]-f[i];H++)v=min(v,cost[i+1][H]+minimum[i+1][H]);
            }
            minimum[i][h]=v;
        }
        if(argc>1 && cell>=atoi(argv[1]))break;
        if(argc>2 && cell<atoi(argv[2]))continue;
        assert(T<pivot && hi>lo && hi<(U(1)<<B) && T+(n+1)*b<1000000);
        for(int h=0;h<=top;h++)left(0,h,phi[h],0);
        U nl=0,nr=0;
        deficit=0;
        step=S/8;
        rows=(S+b+step-1)/step;
        bits=1;
        while(((hi-lo)<<bits) < (U(4)<<B))bits++;
        assert(bits<=17);

        for(int i=0;i<n;i++)nl+=L[i].size();
        assert(nl<(U(1)<<32));
        for(int H=0;H<=max_h[n];H++){
            if(minleft[n][H]+cost[n][H]-phi[H]>=T)continue;
            assert(H<B);
            right(n,H,-phi[H],U(1)<<(B-1-H));
            U m=0;
            for(int i=0;i<n;i++){
                m+=R[i].size();join(i,H);
                R[i].clear();
            }
            nr+=m;
            assert(m<(U(1)<<32));
        }
        assert(deficit<=UINT64_MAX);
        cout<<cell<<" "<<nl<<" "<<nr<<" "<<U(deficit)<<endl;
        for(int i=0;i<n;i++)L[i].clear();
    }
}
