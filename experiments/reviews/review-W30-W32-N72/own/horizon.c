// How the W32 count grows when the time window is longer than k-7 steps.
// For B=2^k, H=2^(k+h): count y in (B,2B), y not divisible by a, that exceed H before
// returning to <=B within T steps, for T = k-7, 2(k-7), 4(k-7) and "unlimited" (cap 100000 steps).
// Usage: horizon kmin kmax a c   (rule: odd v -> (a v + c)/2)
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
int main(int argc,char**argv){
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]); long a=atol(argv[3]),c=atol(argv[4]);
  for(int k=kmin;k<=kmax;k++){
    long B=1L<<k; int n=k-7;
    for(int h=2;h<=8;h++){
      I H=(I)B<<h; long cnt[4]={0,0,0,0}; long capped=0;
      for(long y=B+1;y<2*B;y++){
        if(y%a==0) continue;
        I v=y; long t=0; int hit=0;
        while(t<100000){ v=(v&1)?(a*v+c)/2:v/2; t++; if(v<=B)break; if(v>H){hit=1;break;} }
        if(!hit && t>=100000) capped++;
        if(hit){ if(t<=n)cnt[0]++; if(t<=2*n)cnt[1]++; if(t<=4*n)cnt[2]++; cnt[3]++; }
      }
      double s=(double)(1L<<k)/(double)(1L<<h);
      printf("%d %d %ld %ld %ld %ld  ratios %.4f %.4f %.4f %.4f capped=%ld\n",k,h,cnt[0],cnt[1],cnt[2],cnt[3],cnt[0]/s,cnt[1]/s,cnt[2]/s,cnt[3]/s,capped);
    }
  }
}
