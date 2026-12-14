/* Independent check of W25 section 2 for one band [2^(k-1), 2^k), for both signs (3x+s, s=+1 or -1).
   For every odd x in the band:
   - run: number of consecutive odd inputs x_0=x, x_1=U(x_0), ... that lie in the band (cap 10*k);
   - words: for starts whose next k odd values stay in the band, the divisor word (each divisor 2 or 4);
     count distinct words and the most starts sharing one word;
   - edge (s=+1 only): odd moves from x to the next retained label or 1, its level, and the largest value met;
     compared with the W25 budget 1+sum_{j=2}^{level}(3j+1), level=k+[x retained], and with 3^level.
   - stage (s=+1, x unretained): odd moves until the path stops (label or 1) or meets an odd input below 2^(k-1).
   usage: sec2 sign kmin kmax */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128; typedef long long ll;
static int S;
static int bl(u128 x){int n=0;while(x){x>>=1;n++;}return n;}
static u128 T(u128 x){return (x&1)?(3*x+S)/2:x/2;}
static u128 U(u128 x,int*a){u128 w=3*x+S;int e=0;while(!(w&1)){w>>=1;e++;}if(a)*a=e;return w;}
static int lab(u128 x){ if(x<=1||!(x&1))return 0; int k=bl(x);u128 B=(u128)1<<k;
  if(U(x,0)<=B)return 0; u128 y=x; for(int j=1;j<=k;j++){y=T(y);if(y<=B/2)return 0;} return 1;}
static int cmpu(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
int main(int c,char**v){
  S=atoi(v[1]); int kmin=atoi(v[2]),kmax=atoi(v[3]);
  for(int k=kmin;k<=kmax;k++){
    u128 B=(u128)1<<k, lo=B/2; int maxrun=0; ll capped=0;
    size_t nw=0; u128*W=malloc(sizeof(u128)*(size_t)(B/4+2));
    int maxcost=0,maxstage=0,budfail=0,levfail=0,exfail=0,stagefail=0; double maxratio=0;
    for(u128 x=lo+1;x<B;x+=2){
      /* run */
      u128 y=x; int m=0; u128 word=0; int okw=1;
      while(y>=lo&&y<B&&y>1&&m<10*k){ int a; u128 z=U(y,&a); if(m<k){word=word*4+a; } y=z; m++; }
      if(m>=10*k)capped++;
      if(m>maxrun)maxrun=m;
      if(m>=k+1) W[nw++]=word; /* x has k moves left inside the band: x_1..x_k in band */
      if(S!=1)continue;
      /* edge */
      int r=lab(x); int level=k+r; int budget=1; for(int j=2;j<=level;j++)budget+=3*j+1;
      u128 bound=1; for(int j=0;j<level;j++)bound*=3;
      u128 z=x; int cnt=0; u128 big=0; int stage=-1;
      while(1){
        u128 t=z; z=U(z,0); cnt++;
        /* largest value met between the two odd inputs (all shortcut values) */
        { u128 q=t; while(1){ q=T(q); if(q>big)big=q; if(q==z)break; } }
        if(!r&&stage<0&&(z==1||lab(z)||z<lo)) stage=cnt;
        if(z==1||lab(z))break;
        if(cnt>100000){printf("no label\n");return 1;}
      }
      if(cnt>budget)budfail++; if(bl(z)>level)levfail++; if(big>=bound)exfail++;
      if(cnt>maxcost)maxcost=cnt; if(!r){ if(stage>maxstage)maxstage=stage; if(stage>3*k+1)stagefail++; }
      double ra=(double)cnt/budget; if(ra>maxratio)maxratio=ra;
    }
    qsort(W,nw,sizeof(u128),cmpu); size_t d=0,most=0,run=0;
    for(size_t i=0;i<nw;i++){ if(i==0||W[i]!=W[i-1]){d++;run=1;}else run++; if(run>most)most=run; }
    printf("s=%+d k=%d maxrun=%d (2k+1=%d) capped_runs=%lld starts_with_k_moves=%zu distinct_words=%zu (k+1=%d) max_starts_per_word=%zu",
      S,k,maxrun,2*k+1,capped,nw,d,k+1,most);
    if(S==1) printf(" | edge: max_odd_moves=%d max_moves/budget=%.3f budget_fail=%d level_fail=%d excursion>=3^level=%d | stage: max=%d (3k+1=%d) fail=%d",
      maxcost,maxratio,budfail,levfail,exfail,maxstage,3*k+1,stagefail);
    printf("\n"); fflush(stdout); free(W);
  }
}
