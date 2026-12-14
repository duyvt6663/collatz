// W94 from the statement. Compile with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <thread>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U = unsigned __int128;
using Count = unsigned long long;
constexpr int Q = 1<<22;
constexpr U B = U(2075)<<60;
constexpr int cap = 1053;
U three[77]{1};
unsigned factor[9][6561], limitQ[77][77];
int signum = 1;
int bits = 76, gate = 81;
U bottom = B, top = 16*B;
bool small = false;

U advance1(U y) {
    if (!(y&1)) return y>>1;
    assert(y <= (~U(0)-1)/3);
    return (signum==1 ? 3*y+1 : 3*y-1)>>1;
}
ostream& number(U x) {
    if(x>=10) number(x/10);
    return cout << unsigned(x%10);
}

// Generate inverse constraints using *forward* words. At length s,
// each odd start below 2^s supplies one word beginning with an odd.
// Lifts by 2^s change the endpoint by exactly 3^r.
void prepare() {
    for(int n=1;n<=76;n++) three[n]=3*three[n-1];
    for(int l=0;l<=8;l++) fill_n(factor[l],6561,Q);
    for(int s=1;s<=12;s++) for(int x=1;x<(1<<s);x+=2) {
        U y=x;
        int r=0;
        for(int j=0;j<s;j++) {
            r+=y&1;
            y=advance1(y);
        }
        if(r>8 || three[r]<=(1u<<s)) continue;
        unsigned f=(Q>>s)*three[r];
        for(int l=r;l<=8;l++)
            for(int t=y%three[r];t<int(three[l]);t+=int(three[r]))
                factor[l][t]=max(factor[l][t],f);
    }
    for(int j=0;j<=bits;j++) for(int k=0;k<=j;k++)
        if(three[k]<=(U(6)<<j)) limitQ[j][k]=unsigned((three[k]*Q)>>j)+2;
    for(int l=0;l<=8;l++) {
        int changed=0;
        for(int i=0;i<int(three[l]);i++) changed+=factor[l][i]>Q;
        cout<<"level "<<l<<" raised "<<changed<<" of "<<unsigned(three[l])<<"\n";
    }
}

struct Node { U x,y; int j,k; }; // x is a low-bit representative
struct Counts {
    Count seen[77]{}, high[77]{}, low[77]{}, pred[77]{}, live[77]{};
    Count direct[151]{}, cutHigh[151]{}, cutLow[151]{}, cutPred[151]{};
    Count drops[cap+2]{}, outside=0;
    U weights[77][3]{}; // number of actual integers in pruned classes
    void reject(int j,U residue,int cause) {
        U period=U(1)<<j;
        // Count lifts in [bottom,top), including the partial final period.
        weights[j][cause]+=((top+period-1-residue)>>j)-((bottom+period-1-residue)>>j);
    }
    int best=0,last=0;
    U bestX=0,lastX=0;
    void merge(const Counts& c) {
        for(int i=0;i<=76;i++) {
            for(int t=0;t<3;t++) weights[i][t]+=c.weights[i][t];
            seen[i]+=c.seen[i]; high[i]+=c.high[i]; low[i]+=c.low[i];
            pred[i]+=c.pred[i]; live[i]+=c.live[i];
        }
        for(int i=0;i<=150;i++) {
            direct[i]+=c.direct[i]; cutHigh[i]+=c.cutHigh[i];
            cutLow[i]+=c.cutLow[i]; cutPred[i]+=c.cutPred[i];
        }
        for(int i=0;i<=cap+1;i++) drops[i]+=c.drops[i];
        outside+=c.outside;
        if(c.best>best) {best=c.best; bestX=c.bestX;}
        if(c.last>last) {last=c.last; lastX=c.lastX;}
    }
    void finish(Node n) {
        U x=n.x,y=n.y;
        if(x<bottom || x>=top) {outside++;return;}
        // One trajectory, two stopping conditions. After gate, failure
        // of a diagnostic never stops the first-descent computation.
        bool diagnostic=true;
        for(int j=bits;;j++) {
            if(j>bits) y=advance1(y);
            if(diagnostic && j<=150) {
                if(y<x) {cutLow[j]++;diagnostic=false;}
                else if(y>6*x) {cutHigh[j]++;diagnostic=false;}
                else if(y*Q<x*factor[8][unsigned(y%6561)]) {
                    cutPred[j]++; diagnostic=false;
                }
                if(!diagnostic && j<=gate) return;
                if(diagnostic) {
                    direct[j]++;
                    if(j>best) {best=j; bestX=x;}
                }
            }
            if(j==gate && small) {
                cout<<"pass ";number(x)<<" ";number(y)<<"\n";
            }
            if(y<x || j==cap) {
                int drop=y<x ? j : cap+1;
                drops[drop]++;
                if(drop>last) {last=drop; lastX=x;}
                if(small) {cout<<"drop "; number(x)<<" "<<drop<<"\n";}
                break;
            }
        }
    }
    // Iterative low-bit DFS. Split by digit, not by parity.
    void scan(Node start,int end,vector<Node>* jobs=nullptr) {
        Node stack[80];
        int size=0;
        stack[size++]=start;
        while(size) {
            Node n=stack[--size];
            int j=n.j,k=n.k;
            if(j==end && jobs) {jobs->push_back(n);continue;}
            seen[j]++;
            auto hi=limitQ[j][k];
            if(!hi) {high[j]++;reject(j,n.x,0);continue;}
            if(hi<Q) {low[j]++;reject(j,n.x,1);continue;}
            int l=min(8,k);
            if(hi<factor[l][unsigned(n.y%unsigned(three[l]))]) {pred[j]++;reject(j,n.x,2);continue;}
            live[j]++;
            if(j==bits) {finish(n);continue;}
            U z=n.y+three[k];
            stack[size++]={n.x+(U(1)<<j),advance1(z),j+1,k+int(z&1)};
            stack[size++]={n.x,advance1(n.y),j+1,k+int(n.y&1)};
        }
    }
    void print() {
        Count total=0, expanded=0;
        cout<<"depth seen high low predecessor live\n";
        for(int j=0;j<=bits;j++) {
            assert(seen[j]==high[j]+low[j]+pred[j]+live[j]);
            if(j) assert(seen[j]==2*live[j-1]);
            cout<<j<<" "<<seen[j]<<" "<<high[j]<<" "<<low[j]<<" "<<pred[j]<<" "<<live[j]<<"\n";
            total+=seen[j];
            if(j<bits) expanded+=live[j];
        }
        cout<<"total "<<total<<" expanded "<<expanded<<" outside "<<outside<<"\n";
        cout<<"step high low predecessor passed\n";
        Count left=live[bits]-outside;
        for(int j=bits;j<=150;j++) {
            assert(left==direct[j]+cutHigh[j]+cutLow[j]+cutPred[j]);
            left=direct[j];
            cout<<j<<" "<<cutHigh[j]<<" "<<cutLow[j]<<" "<<cutPred[j]<<" "<<left<<"\n";
        }
        U account=live[bits]-outside;
        cout<<"weighted depth high low predecessor\n";
        for(int j=0;j<=bits;j++) {
            cout<<"weight "<<j;
            for(U w:weights[j]) {cout<<" ";number(w);account+=w;}
            cout<<"\n";
        }
        assert(account==top-bottom);
        Count done=0;
        for(int j=gate+1;j<=cap+1;j++) if(drops[j]) {
            cout<<"first "<<j<<" "<<drops[j]<<"\n";
            done+=drops[j];
        }
        assert(done==direct[gate]);
        cout<<"continued "<<done<<" unresolved "<<drops[cap+1]<<" best "<<best<<" at ";
        number(bestX)<<" latest "<<last<<" at ";number(lastX)<<"\n";
        assert(!drops[cap+1] || small);
    }
};
int main(int argc,char** argv) {
    if(argc==2 && string(argv[1])=="table") {
        prepare();
        for(int l=0;l<=8;l++) for(int i=0;i<int(three[l]);i++)
            cout<<factor[l][i]<<"\n";
        return 0;
    }
    if(argc==2) {
        small=true; signum=stoi(argv[1]); assert(signum==1 || signum==-1);
        bits=21; gate=26; bottom=U(1)<<17; top=U(1)<<21;
    } else assert(argc==1);
    prepare();
    Counts result;
    if(small) result.scan({0,0,0,0},bits);
    else {
        vector<Node> jobs;
        result.scan({0,0,0,0},24,&jobs);
        cout<<"jobs "<<jobs.size()<<endl;
        constexpr int workers=6;
        Counts part[workers];
        vector<thread> pool;
        for(int t=0;t<workers;t++)
            pool.emplace_back([&,t] {
                for(size_t i=t;i<jobs.size();i+=workers)
                    part[t].scan(jobs[i],bits);
            });
        for(auto& th:pool) th.join();
        for(auto& c:part) result.merge(c);
    }
    result.print();
}
