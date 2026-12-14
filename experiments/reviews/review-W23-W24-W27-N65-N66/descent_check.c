/* Independent descent check: every endpoint y+i*v (i<c) must fall below B=2075*2^60
   under x -> (3x+sign)/2^a.  128-bit arithmetic with an overflow guard. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static u128 parse(const char *s){u128 r=0;while(*s>='0'&&*s<='9'){r=r*10+(*s-'0');s++;}return r;}
int main(int argc,char**argv){
  int sign=atoi(argv[1]); FILE*f=fopen(argv[2],"r"); char a[64],b[64],c[64],d[64];
  u128 B=((u128)2075)<<60, LIM=((u128)1)<<124;
  long long total[2]={0,0}; int worst[2]={0,0}; double peakbits=0; u128 peak=0;
  while(fscanf(f,"%63s %63s %63s %63s",a,b,c,d)==4){
    int idx = strcmp(a,"3781")==0?0:1;
    u128 y=parse(b), v=parse(c); long long cnt=atoll(d);
    for(long long i=0;i<cnt;i++){
      u128 x=y+(u128)i*v; int k=0;
      while(x>=B){
        if(x>=LIM){printf("overflow\n");return 2;}
        x = sign>0 ? 3*x+1 : 3*x-1;
        while(!(x&1)) x>>=1;
        if(x>peak) peak=x;
        k++; if(k>100000){printf("no descent\n");return 3;}
      }
      total[idx]++; if(k>worst[idx]) worst[idx]=k;
    }
  }
  int bits=0; while(peak>>bits) bits++;
  printf("sign %+d: cap3781 %lld endpoints, max %d odd steps; cap44247 %lld endpoints, max %d odd steps; peak value < 2^%d\n",
         sign,total[0],worst[0],total[1],worst[1],bits);
  return 0;
}
