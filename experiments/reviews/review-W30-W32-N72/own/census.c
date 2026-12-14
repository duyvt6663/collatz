// Independent forward census for W30 (no parity-coding shortcut: future words are simulated).
// Part 1 (k=29): every x in [1,2^29) tested for T^i(x) > 2^29, 1<=i<=29. Reports survivors, distinct y,
//   distinct future words of length s (by simulation) and the largest multiplicity, for s=17,18,29,
//   and how many survivors have the given 35-step word's first s decisions.
// Part 2 (k=2..33): count survivors whose next k decisions are all odd (simulated).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 U;
typedef unsigned long long u64;
static U T(U v){ return (v&1)? (3*v+1)/2 : v/2; }
static int cmp(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
static u64 word(U y,int s){ u64 w=0; for(int j=0;j<s;j++){ w|=(u64)(y&1)<<j; y=T(y);} return w; }
int main(){
  const char *pat="11011101110101111111011111111111111";
  int k=29; u64 B=1ULL<<k;
  u64 cap=4000000, n=0; u64 *ys=malloc(cap*8), *xs=malloc(cap*8);
  for(u64 x=1;x<B;x++){
    U v=x; int ok=1;
    for(int i=0;i<k;i++){ v=T(v); if(v<=B){ok=0;break;} }
    if(ok){ ys[n]=(u64)v; xs[n]=x; n++; }
  }
  printf("k=29 survivors %llu\n",n);
  u64 *t=malloc(n*8); memcpy(t,ys,n*8); qsort(t,n,8,cmp);
  u64 d=0; for(u64 i=0;i<n;i++) if(i==0||t[i]!=t[i-1]) d++;
  printf("distinct y %llu\n",d);
  int ss[3]={17,18,29};
  for(int q=0;q<3;q++){
    int s=ss[q];
    for(u64 i=0;i<n;i++) t[i]=word(ys[i],s);
    qsort(t,n,8,cmp);
    u64 used=0,worst=0,run=0,single=0;
    for(u64 i=0;i<n;i++){ if(i==0||t[i]!=t[i-1]){ if(i&&run==1)single++; used++; run=1;} else run++; if(run>worst)worst=run; }
    if(run==1)single++;
    printf("s=%d patterns_seen %llu of %llu  absent %llu  max_mult %llu singles %llu\n",s,used,1ULL<<s,(1ULL<<s)-used,worst,single);
  }
  int pre[6]={14,20,24,29,32,35};
  for(int q=0;q<6;q++){
    int s=pre[q]; u64 c=0, ex=0;
    for(u64 i=0;i<n;i++){
      U v=ys[i]; int ok=1;
      for(int j=0;j<s;j++){ if((int)(v&1)!=pat[j]-'0'){ok=0;break;} v=T(v); }
      if(ok){ c++; ex=xs[i]; }
    }
    printf("prefix s=%d matches %llu%s",s,c, c==1?"":"\n");
    if(c==1) printf(" (x=%llu)\n",ex);
  }
  { U v=479707247; for(int i=0;i<64;i++) v=T(v); printf("T^64(479707247)=%llu bits=%d\n",(u64)v,64-__builtin_clzll((u64)v)); }
  // Part 2
  for(int kk=2;kk<=33;kk++){
    u64 BB=1ULL<<kk, surv=0, hits=0;
    u64 start = (kk<=31)? (BB/2+1)|1 : ((2*BB)/3)|1;   // k>=32: odd x > 2B/3 suffice (T(x)>B needs x>(2B-1)/3)
    for(u64 x=start;x<BB;x+=2){
      U v=x; int ok=1;
      for(int i=0;i<kk;i++){ v=T(v); if(v<=BB){ok=0;break;} }
      if(!ok) continue;
      surv++;
      int allodd=1; for(int j=0;j<kk;j++){ if(!(v&1)){allodd=0;break;} v=T(v); }
      hits+=allodd;
    }
    printf("allodd k=%d survivors %llu hits %llu\n",kk,surv,hits);
  }
  return 0;
}
