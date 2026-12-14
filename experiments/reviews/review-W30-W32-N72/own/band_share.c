// What share of the surviving starts lands in W32's first band (B < y < 2B) at step k?
#include <stdio.h>
typedef unsigned __int128 U; typedef unsigned long long u64;
static U T(U v){ return (v&1)? (3*v+1)/2 : v/2; }
int main(){
  for(int k=16;k<=29;k++){
    u64 B=1ULL<<k, s=0, band=0;
    for(u64 x=((2*B)/3)|1;x<B;x+=2){ U v=x; int ok=1; for(int i=0;i<k;i++){ v=T(v); if(v<=B){ok=0;break;} } if(ok){ s++; if(v<2*B) band++; } }
    printf("k=%d survivors %llu in_first_band %llu share %.4f\n",k,s,band,(double)band/s);
  }
}
