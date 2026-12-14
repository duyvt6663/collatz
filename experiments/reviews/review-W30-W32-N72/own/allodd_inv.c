// Independent inverse search for W30's all-odd test, k=2..39: is there a survivor x (k bits,
// T^i(x) > 2^k for 1<=i<=k) whose step-k value y has its next k decisions all odd, i.e. y = j*2^k - 1?
// Uses only W28's interval lemma: x < B*y/3^a < x + (k+1)/3 where a = number of odd steps in the first k.
// Candidates are taken from a generous window and replayed forward, so the lemma only limits the search.
// Self-test: for k=8..22 every forward survivor is recovered from its own y.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 U;
typedef unsigned long long u64;
static U T(U v){ return (v&1)? (3*v+1)/2 : v/2; }
static int surv(u64 x,int k,U *yo){ U B=(U)1<<k, v=x; for(int i=0;i<k;i++){ v=T(v); if(v<=B) return 0;} *yo=v; return 1; }
// returns number of survivors x with T^k(x)==y found from y
static int inverse(U y,int k,u64 want,int *found_want){
  U B=(U)1<<k; U p=1; int hits=0;
  for(int a=0;a<=k;a++,p*=3){
    U r=(B*y)/p;                       // floor(B y / 3^a)
    long long lo=(long long)r-(k+1)/3-2, hi=(long long)r+1;
    if(hi<(long long)(2*B/3)) continue;
    if(lo>(long long)B) continue;
    if(lo<1) lo=1;
    for(long long x=lo;x<=hi && x<(long long)B;x++){
      if(!(x&1)) continue;
      U yy; if(surv((u64)x,k,&yy) && yy==y){ hits++; if((u64)x==want) *found_want=1; }
    }
  }
  return hits;
}
int main(){
  for(int k=8;k<=22;k++){
    u64 B=1ULL<<k, n=0, miss=0;
    for(u64 x=(B/2)|1;x<B;x+=2){ U y; if(surv(x,k,&y)){ n++; int f=0; inverse(y,k,x,&f); if(!f) miss++; } }
    printf("selftest k=%d survivors %llu missed %llu\n",k,n,miss);
  }
  for(int k=2;k<=39;k++){
    U B=(U)1<<k, P=1; for(int i=0;i<k;i++) P*=3;
    u64 tried=0; int hits=0;
    for(U y=2*B-1; y<P; y+=B){ tried++; int f=0; hits+=inverse(y,k,0,&f); }
    printf("allodd-inverse k=%d candidates_y %llu hits %d\n",k,tried,hits);
  }
}
