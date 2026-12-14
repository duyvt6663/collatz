// own_orders.cpp - independent exact minimum forward-recurrence orders (W68 check).
// Reads lines "n j word01" and prints "n j r0 r1 r2 capped anchored".
// Exactness: ranks are computed modulo p = 2^61-1. Every nonzero minor of the matrices used is,
// up to sign, a minor of a 0/1 matrix with at most r+1 <= 36 columns, and Hadamard's bound for
// 0/1 matrices gives |det| <= (k+1)^((k+1)/2)/2^k < 1.6e18 < p for k <= 36. So ranks mod p equal
// ranks over Q, and the feasibility test below is exact over Q.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
#include <cstdlib>
#include <algorithm>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static const u64 P = (1ULL<<61)-1;
static inline u64 md(u128 z){u64 lo=(u64)(z&P), hi=(u64)(z>>61); u64 s=lo+hi; if(s>=P) s-=P; return s;}
static inline u64 mul(u64 a,u64 b){return md((u128)a*b);}
static inline u64 sub(u64 a,u64 b){return a>=b?a-b:a+P-b;}
static u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
static u64 inv(u64 a){return pw(a,P-2);}

// rank of a small dense matrix (rows x cols), destroys input
static int rankm(std::vector<std::vector<u64>>& A,int cols){
  int rk=0; int rows=A.size();
  for(int c=0;c<cols && rk<rows;c++){
    int piv=-1; for(int i=rk;i<rows;i++) if(A[i][c]){piv=i;break;}
    if(piv<0) continue; std::swap(A[piv],A[rk]);
    u64 iv=inv(A[rk][c]);
    for(int i=rk+1;i<rows;i++) if(A[i][c]){u64 f=mul(A[i][c],iv); for(int k=c;k<cols;k++) A[i][k]=sub(A[i][k],mul(f,A[rk][k]));}
    rk++;
  }
  return rk;
}
// all erasure sets: exactly min(4,m) rows, forming at most k runs (k=0: empty set)
static std::map<std::pair<int,int>,std::vector<std::vector<int>>> cache;
static const std::vector<std::vector<int>>& masks(int m,int k){
  auto key=std::make_pair(m,k); auto it=cache.find(key); if(it!=cache.end()) return it->second;
  std::vector<std::vector<int>> out;
  if(k==0){ out.push_back({}); }
  else if(m<=4){ std::vector<int> all; for(int i=0;i<m;i++) all.push_back(i); out.push_back(all);}
  else {
    for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++)for(int d=c+1;d<m;d++){
      int runs=1+(b!=a+1)+(c!=b+1)+(d!=c+1); if(runs<=k) out.push_back({a,b,c,d});
    }
  }
  return cache[key]=out;
}
// is there a forward rule of order r with erasures allowed by (k)?
static bool feasible(const std::vector<int>& e,int r,int k){
  int n=e.size(), m=n-r;
  // augmented rows [H_i (r cols) | unit_i (m cols)]; eliminate H part -> left nullspace
  std::vector<std::vector<u64>> A(m, std::vector<u64>(r+m,0));
  for(int i=0;i<m;i++){ for(int j=0;j<r;j++) A[i][j]=e[i+j]; A[i][r+i]=1; }
  int rk=0;
  for(int c=0;c<r && rk<m;c++){
    int piv=-1; for(int i=rk;i<m;i++) if(A[i][c]){piv=i;break;}
    if(piv<0) continue; std::swap(A[piv],A[rk]); u64 iv=inv(A[rk][c]);
    for(int i=0;i<m;i++) if(i!=rk && A[i][c]){u64 f=mul(A[i][c],iv); for(int kk=c;kk<r+m;kk++) A[i][kk]=sub(A[i][kk],mul(f,A[rk][kk]));}
    rk++;
  }
  // rows rk..m-1 have zero H part; their unit parts Y span the left nullspace of H
  int q=m-rk;
  std::vector<std::vector<u64>> Y(q, std::vector<u64>(m));
  std::vector<u64> Yt(q,0);
  for(int a=0;a<q;a++){ for(int i=0;i<m;i++) Y[a][i]=A[rk+a][r+i];
    u64 s=0; for(int i=0;i<m;i++) if(e[i+r]) s=(s+Y[a][i])%P; Yt[a]=s; }
  bool zero=true; for(u64 x:Yt) if(x) zero=false;
  if(zero) return true;            // target already in the span: no erasure needed
  if(k==0) return false;
  for(const auto& D: masks(m,k)){
    int w=D.size();
    std::vector<std::vector<u64>> Z(q, std::vector<u64>(w+1)), Z2(q, std::vector<u64>(w));
    for(int a=0;a<q;a++){ for(int b=0;b<w;b++){Z[a][b]=Y[a][D[b]]; Z2[a][b]=Y[a][D[b]];} Z[a][w]=Yt[a]; }
    if(rankm(Z,w+1)==rankm(Z2,w)) return true;
  }
  return false;
}
static int minorder(const std::vector<int>& e,int k){
  int n=e.size(); int lo=0, hi=std::min(n,35);   // order n = no equations left
  if(!feasible(e,hi,k)){ fprintf(stderr,"order above 35 needed\n"); exit(2);}
  while(lo<hi){ int mid=(lo+hi)/2; if(feasible(e,mid,k)) hi=mid; else lo=mid+1; }
  return lo;
}
static bool cover2(const std::vector<int>& F){ // at most 2 intervals, total length <= 4
  if(F.empty()) return true; int L=F.size();
  int best=F[L-1]-F[0]+1;
  for(int s=0;s+1<L;s++) best=std::min(best,(F[s]-F[0]+1)+(F[L-1]-F[s+1]+1));
  return best<=4;
}
static int capped(const std::vector<int>& e,bool anchored){
  int n=e.size();
  for(int r=anchored?1:0;r<n;r++){
    int m=n-r;
    if(!anchored){ std::vector<int> F; for(int i=0;i<m;i++) if(e[i+r]) F.push_back(i); if(cover2(F)) return r; }
    for(int j=0;j<(anchored?1:r);j++){ std::vector<int> F; for(int i=0;i<m;i++) if(e[i+r]!=e[i+j]) F.push_back(i); if(cover2(F)) return r; }
  }
  return n;
}
int main(){
  int n,j; char buf[256];
  while(scanf("%d %d %255s",&n,&j,buf)==3){
    std::vector<int> e; for(int i=0;i<n;i++) e.push_back(buf[i]-'0');
    printf("%d %d %d %d %d %d %d\n",n,j,minorder(e,0),minorder(e,1),minorder(e,2),capped(e,false),capped(e,true));
    fflush(stdout);
  }
}
