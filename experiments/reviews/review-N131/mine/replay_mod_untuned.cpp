#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t;
using H=__uint128_t;
using I=uint32_t;
constexpr int F=4096,M=512,D=F*M,Q=1<<20;
constexpr U span=U(1)<<56;
constexpr bool tuned=false;
constexpr int baseCost=(tuned?7:4)*(Q/512);
int n=65,cut=tuned?46:47,s=27;
U term[65][66],origin,C[66][66];
int SH=30; U ZZ=0,ZV=0;
I price[3][3*F];
void init(bool test) {
    H p=1;
    for(int i=0;i<65;i++) p*=3;
    auto grid=[&](H x) {
        U r=0;
        for(int i=0;i<64;i++) {
            x*=2; r*=2;
            if(x>=p) {x-=p;r++;}
        }
        return test?r>>SH:r;
    };
    origin=grid((p-1)/2)+ZZ;
    H pow3=1;
    for(int i=0;i<n;i++,pow3*=3) {
        H x=pow3;
        for(int t=1;t<=2*i+3;t++) {
            x=(x+(x%2)*p)/2;
            int k=2*i+3-t;
            if(k<=i+1) term[i][k]=grid(x);
        }
    }
    for(int i=0;i<=65;i++) {
        C[i][0]=1;
        for(int k=1;k<=i;k++) C[i][k]=C[i-1][k-1]+C[i-1][k];
    }
    for(int d=0;d<3;d++) for(int e=31;e<=F;e++)
        price[d][F+e]=max(0,min(Q,((16+8*d)*Q+e-2)/(e-1))-baseCost);
}
struct Part {
    vector<U> x,y[3];
    vector<I> pos[3];
    void index() {
        for(int d=0;d<3;d++) if(!y[d].empty()) {
            sort(y[d].begin(),y[d].end());
            auto &a=pos[d];
            a.resize(4097);
            for(U v:y[d]) ++a[1+(v>>52)];
            for(int i=1;i<=4096;i++) a[i]+=a[i-1];
        }
    }
};
using Boxes=vector<I>[M+1];
struct Side {
    vector<Part> parts;
    bool left;
    Side(int start,int end,int prev,int low,int high,bool force,bool first):left(first) {
        int mid=(start+end)/2;
        for(int q=max(prev,low-(end-mid));q<=min(high-int(force),prev+mid-start);q++) {
            parts.emplace_back();
            Part &a=parts.back();
            auto enumerate=[&](auto &self,int i,int k,U z,bool front)->void {
                int stop=front?mid:end;
                if(k>(front?q:high)||k+stop-i<(front?q:low)) return;
                if(i==stop) {
                    if(front) a.x.push_back(left?origin+z:ZV-z);
                    else a.y[left?0:min(2,s-k)].push_back(left?z:0-z);
                    return;
                }
                if(!force||i+1!=end) self(self,i+1,k,z+term[i][k],front);
                self(self,i+1,k+1,z+term[i][k+1],front);
            };
            enumerate(enumerate,start,prev,0,true);
            enumerate(enumerate,mid,q,0,false);
            a.index();
        }
    }
    U fill(Boxes &b,U base) const {
        for(auto &v:b) v.clear();
        U count=0,width=span+(left?U(F)<<26:0);
        for(auto &a:parts) for(I d=0;d<3;d++) if(!a.y[d].empty()) {
            auto &y=a.y[d];
            for(U x:a.x) {
                U lo=base-x;
                size_t h=a.pos[d][lo>>52];
                while(h<y.size() && y[h]<lo) h++;
                for(size_t r=h;r<y.size();r++) {
                    U delta=y[r]-lo;
                    if(delta>=width) break;
                    I z=delta>>26;
                    b[z/D].push_back((z%D)|(d<<30));
                    count+=delta<span;
                }
                if(lo+width<lo) for(U v:y) {
                    U delta=v-lo;
                    if(v>=lo || delta>=width) break;
                    I z=delta>>26;
                    b[z/D].push_back((z%D)|(d<<30));
                    count+=delta<span;
                }
            }
        }
        return count;
    }
};
struct Job {int j,k;U l,r;};
struct Result {U words,cost;};
Result run(Job job) {
    auto [j,k,l,r]=job;
    Side a(0,j,0,k,k,j+k>cut,true),b(j,n,k,k,s,false,false);
    U nl=0,nr=0;
    H cost=0;
    Boxes u,v;
    vector<int> tmp;
    for(int t=0;t<256;t++) {
        U base=span*t;
        nl+=a.fill(u,base);
        nr+=b.fill(v,base);
        for(int m=0;m<M;m++) if(!v[m].empty()) {
            int ix[M+2]={};
            for(I z:u[m]) ++ix[z/F];
            for(int i=1;i<M;i++) ix[i]+=ix[i-1];
            ix[M]=ix[M-1];
            tmp.resize(u[m].size());
            for(I z:u[m]) tmp[--ix[z/F]]=z;
            for(I z:u[m+1]) if(z<F) tmp.push_back(D+z);
            ix[M+1]=tmp.size();
            assert(H(tmp.size())*v[m].size()*Q < (H(1)<<64));
            U sub=0;
            for(I w:v[m]) {
                int z=w%(1u<<30),h=z/F;
                auto p=price[w>>30];
                for(int i=ix[h];i<ix[h+2];i++) sub+=p[F+tmp[i]-z];
            }
            cost+=sub;
        }
    }
    if(nl!=l || nr!=r) fprintf(stderr,"error %d %d %llu %llu expected %llu %llu\n",j,k,(unsigned long long)nl,(unsigned long long)nr,(unsigned long long)l,(unsigned long long)r);
    assert(nl==l && nr==r && cost<(H(1)<<64));
    fprintf(stderr,"%d %d %llu %llu %llu\n",j,k,(unsigned long long)l,
            (unsigned long long)r,(unsigned long long)cost);
    return {l*r,U(cost)};
}
int main(int argc,char **argv) {
    bool test=argc==5;
    if(getenv("SH"))SH=atoi(getenv("SH")); if(getenv("Z"))ZZ=strtoull(getenv("Z"),0,0); if(getenv("ZV"))ZV=strtoull(getenv("ZV"),0,0);
    if(test){ n=atoi(argv[1]);cut=atoi(argv[2]);s=atoi(argv[3]); }
    init(test);
    vector<Job> jobs;
    for(int j=1;j<=cut;j++) for(int k=0;k<=min(s,j);k++) {
        if(j+k!=cut && !(j+k==cut+1 && k)) continue;
        U l=j+k==cut?C[j][k]:C[j-1][k-1],r=0;
        for(int i=0;i<=min(s-k,n-j);i++) r+=C[n-j][i];
        jobs.push_back({j,k,l,r});
    }
    vector<Result> res(jobs.size());
    atomic<size_t> next{0};
    auto worker=[&] {
        for(;;) {
            auto i=next++;
            if(i>=jobs.size()) break;
            res[i]=run(jobs[i]);
        }
    };
    thread one(worker),two(worker);
    worker();one.join();two.join();
    H words=0,cost=0,check=0;
    for(auto t:res){words+=t.words;cost+=t.cost;}
    for(int i=0;i<=s;i++) check+=C[n][i];
    assert(words==check && words<(H(1)<<64) && cost<(H(1)<<64));
    printf("%llu %llu\n",(unsigned long long)words,(unsigned long long)cost);
}
