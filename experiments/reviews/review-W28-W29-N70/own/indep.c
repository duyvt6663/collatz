// Independent last-exit check (referee). Plain C, 128-bit arithmetic, no path array.
// Usage: indep SIGN KMAX   (SIGN = 1 for 3n+1, -1 for 3n-1)
// For every level k: enumerate ALL odd x in (B/2,B), test P_k membership from the
// definition (next odd value > B, next k shortcut values > B/2), then for each
// retained start compute (A) unrestricted first arrivals at every higher level and
// (B) first arrivals on the path stopped at the first positive-time value <= B.
// Retention of a candidate is re-simulated from the candidate itself.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int SIGN=1;
static u128 T(u128 x){ return (x&1) ? (3*x+SIGN)/2 : x/2; }
static int bl(u128 v){ int b=0; while(v){b++; v>>=1;} return b; }
static int in_P(u128 v){ // v in P_l, l = bit length of v
  if(!(v&1) || v<=1) return 0;
  int l=bl(v); u128 B=((u128)1)<<l;
  u128 w=3*v+SIGN; while(!(w&1)) w>>=1;     // next odd value
  if(w<=B) return 0;
  u128 y=v; for(int j=1;j<=l;j++){ y=T(y); if(y<=B/2) return 0; }
  return 1;
}
static int is_cycle(u128 v){ // terminal cycles of the shortcut map
  if(SIGN==1) return v==1||v==2;
  static const int m[]={1,5,7,10,17,25,37,55,82,41,61,91,136,68,34};
  for(int i=0;i<15;i++) if(v==(u128)m[i]) return 1; return 0;
}
typedef struct { uint64_t *a; size_t n, cap; } vec;
static void push(vec *v, uint64_t x){ if(v->n==v->cap){ v->cap=v->cap?2*v->cap:64; v->a=realloc(v->a,v->cap*8);} v->a[v->n++]=x; }
static int cmp(const void*a,const void*b){ uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?-1:x>y; }
static size_t uniq(vec *v){ if(!v->n) return 0; qsort(v->a,v->n,8,cmp); size_t j=1; for(size_t i=1;i<v->n;i++) if(v->a[i]!=v->a[j-1]) v->a[j++]=v->a[i]; v->n=j; return j; }
#define H 80
int main(int argc,char**argv){
  SIGN=atoi(argv[1]); int K=atoi(argv[2]); int K0=argc>3?atoi(argv[3]):2;
  printf("# sign %d\n# k h R_full R_stop E L  setsEqual  [E<=2^(k-h-1)] [E=0 if 2^(k+h)>=3^k] [revisedL] [W25 R<=2^(k-h)]\n",SIGN);
  long bad=0;
  for(int k=K0;k<=K;k++){
    u128 B=((u128)1)<<k;
    vec full[H],stop[H],early[H]; memset(full,0,sizeof full); memset(stop,0,sizeof stop); memset(early,0,sizeof early);
    long nP=0; long maxmerge=0; vec ys={0}; // merge test: step-k values of starts staying > B at times 1..k
    for(u128 x=B/2+1;x<B;x+=2){
      if(!in_P(x)) continue; nP++;
      // (A) unrestricted: walk until terminal cycle, then one more lap of 20 steps
      uint64_t seen=0; // bit l-k set once level l hit
      u128 v=x; long t=0; int extra=-1; int fell=0;
      // (B) is computed in the same walk but with its own flag; recorded only while !fell
      uint64_t seenS=0;
      while(1){
        if(t>0 && v<=B) fell=1;
        int l=bl(v);
        if(t>0 && l>k){
          if(l-k>=H){ fprintf(stderr,"H overflow\n"); return 2; }
          int need = !((seen>>(l-k))&1) || (!fell && !((seenS>>(l-k))&1));
          if(need && in_P(v)){ if(l>64){ fprintf(stderr,"ALERT arrival above 64 bits k=%d l=%d\n",k,l); return 5; }
            if(!((seen>>(l-k))&1)){ seen|=1ull<<(l-k); push(&full[l-k],(uint64_t)v); }
            if(!fell && !((seenS>>(l-k))&1)){ seenS|=1ull<<(l-k); push(&stop[l-k],(uint64_t)v); if(t<=k-1) push(&early[l-k],(uint64_t)v); }
          }
        }
        if(t==k && !fell) push(&ys,(uint64_t)v);
        if(extra<0 && is_cycle(v)) extra=40;
        if(extra==0) break;
        if(extra>0) extra--;
        v=T(v); t++;
        if(v>>63){ fprintf(stderr,"overflow\n"); return 3; }
        if(t>100000){ fprintf(stderr,"unresolved\n"); return 4; }
      }
    }
    // merge statistic
    if(ys.n){ qsort(ys.a,ys.n,8,cmp); long run=1; for(size_t i=1;i<=ys.n;i++){ if(i<ys.n && ys.a[i]==ys.a[i-1]) run++; else { if(run>maxmerge) maxmerge=run; run=1; } } }
    long cap=(k+1+11)/12;
    printf("P %d %ld stayers %zu maxmerge %ld bound %ld %s\n",k,nP,ys.n,maxmerge,cap,maxmerge<=cap?"ok":"FAIL");
    if(maxmerge>cap) bad++;
    for(int h=1;h<H;h++){
      size_t rf=uniq(&full[h]), rs=uniq(&stop[h]); if(!rf && !rs) { free(full[h].a); free(stop[h].a); free(early[h].a); continue; }
      int eq = rf==rs && !memcmp(full[h].a,stop[h].a,rf*8);
      size_t e=uniq(&early[h]); size_t L=rs-e;
      // E and L as defined: E = arrivals with at least one stopped route of time <= k-1
      long double p=1; for(int i=0;i<k;i++) p*=3; long double two=1; for(int i=0;i<k+h;i++) two*=2;
      int high = two>=p;
      int okE = (e<<(h+1)) <= ((size_t)1<<k) || k<5;
      int okCut = !high || e==0;
      int okL = (L<<(h+(high?0:1))) <= ((size_t)1<<k);
      int okR = (rs<<h) <= ((size_t)1<<k);
      if(!eq||!okE||!okCut) bad++;
      printf("%d %d %zu %zu %zu %zu %d %d %d %d %d\n",k,h,rf,rs,e,L,eq,okE,okCut,okL,okR);
      free(full[h].a); free(stop[h].a); free(early[h].a);
    }
    free(ys.a); fflush(stdout);
  }
  printf("# hard failures (set inequality, early bound, cutoff, merge): %ld\n",bad);
  return 0;
}
