// Exact total variation, for Y = 2^n, between
//   integer law: X uniform on [1,Y]
//   reference law: X uniform modulo 3^(n-1) (= independent uniform ternary digits, as far as short words see)
// of (i) the whole set of short R words (length s < n, P = 3^a/2^s >= 1, legal backward from X), and
// (ii) the set of short G words (every nonempty forward prefix has P > 1).
// Independent brute force: backward DFS from every residue, set signatures by commutative hashing.
// Compares with N169's bound TV <= (#cylinders)/Y.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static int n,K; static uint64_t M;
static uint64_t sR,sG; static int inv[64];
static uint64_t mix(uint64_t z){z+=0x9e3779b97f4a7c15ULL;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static const double L23=1.5849625007211562;
static void rec(int s,int a){
  if(s>0 && !(a*L23 > s)) return;      // P >= 1 (equality impossible for s>0)
  uint64_t code=1; for(int i=0;i<s;i++){ code=(code<<1)|inv[s-1-i]; } // forward word: inverse letters reversed
  uint64_t h=mix(code+((uint64_t)s<<40)); sR+=h;
  // G: every nonempty forward prefix P_j>1. forward letter i (1-based) = inv[s-i]
  int A=0,ok=1; for(int j=1;j<=s;j++){A+=inv[s-j]; if(!(A*L23>j)){ok=0;break;}}
  if(ok) sG+=h;
}
static void dfs(uint64_t v,uint64_t m,int s,int a){
  rec(s,a);
  if(s+1>=n) return;
  inv[s]=0; dfs((2*v)%m,m,s+1,a);
  if(m>=3 && v%3==2){ inv[s]=1; uint64_t w=(2*v+m-1)%m; dfs(w/3,m/3,s+1,a+1);}
}
static int cmp(const void*x,const void*y){uint64_t a=*(uint64_t*)x,b=*(uint64_t*)y;return a<b?-1:a>b;}
static double tv(uint64_t*ref,uint64_t nr,uint64_t*in,uint64_t ni){
  qsort(ref,nr,8,cmp); qsort(in,ni,8,cmp);
  uint64_t i=0,j=0; double t=0;
  while(i<nr||j<ni){
    uint64_t key = (j>=ni || (i<nr && ref[i]<=in[j])) ? ref[i] : in[j];
    uint64_t cr=0,ci=0; while(i<nr&&ref[i]==key){cr++;i++;} while(j<ni&&in[j]==key){ci++;j++;}
    t+=fabs((double)cr/nr-(double)ci/ni);
  }
  return t/2;
}
// count cylinders = number of P>=1 words (and G words) of length < n (every such word has a legal class since a<=n-1)
static long long cntR,cntG; static int w[64];
static void enumw(int s,int A){
  if(s>0){ if(A*L23>s){cntR++; int B=0,ok=1; for(int j=1;j<=s;j++){B+=w[j-1]; if(!(B*L23>j)){ok=0;break;}} if(ok)cntG++;} }
  if(s+1>=n) return;
  w[s]=0; enumw(s+1,A); w[s]=1; enumw(s+1,A+1);
}
int main(int argc,char**argv){
  n=atoi(argv[1]); K=n-1; M=1; for(int i=0;i<K;i++) M*=3; uint64_t Y=1ULL<<n;
  uint64_t *gR=malloc(8*M),*gG=malloc(8*M);
  for(uint64_t r=0;r<M;r++){ sR=sG=0; dfs(r,M,0,0); gR[r]=sR; gG[r]=sG; }
  uint64_t *iR=malloc(8*Y),*iG=malloc(8*Y);
  for(uint64_t X=1;X<=Y;X++){ iR[X-1]=gR[X]; iG[X-1]=gG[X]; }
  cntR=cntG=0; enumw(0,0);
  double tR=tv(gR,M,iR,Y), tG=tv(gG,M,iG,Y);
  double beta=0.9499555271883306, delta=1-beta;
  printf("n=%2d Y=2^%d  TV_R=%.5f  bound (1+#R cyl)/Y=%.5f (#=%lld)   TV_G=%.5f  bound (1+#G cyl)/Y=%.5f (#=%lld)   Y^-delta=%.4f\n",
    n,n,tR,(double)(cntR+1)/Y,cntR,tG,(double)(cntG+1)/Y,cntG,pow((double)Y,-delta));
  return 0;
}
