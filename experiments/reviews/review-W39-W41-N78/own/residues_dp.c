/* |R_{q,r}| for larger budgets by a forward dynamic programme over budgets (bitmaps mod 3^i).
   Same recursion as W40 states (so not independent of it); residues_int.c confirms it for r<=2.
   Prints |R_{q,r}|, the mod-3 ceiling 2*3^(q-1), and 2^j for the band j with this q.
   Usage: residues_dp q rmax */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  int q=atoi(argv[1]), R=atoi(argv[2]);
  long long *pw=malloc(sizeof(long long)*(q+1)); pw[0]=1; for(int i=1;i<=q;i++) pw[i]=pw[i-1]*3;
  unsigned char **cur=malloc(sizeof(void*)*(R+1)), **nxt=malloc(sizeof(void*)*(R+1));
  for(int b=0;b<=R;b++){ cur[b]=calloc(pw[q],1); nxt[b]=calloc(pw[q],1); cur[b][0]=1; }
  for(int i=1;i<=q;i++){
    long long m=pw[i], mp=pw[i-1];
    /* inverse of 2 mod 3^i is (m+1)/2 */
    long long inv2=(m+1)/2;
    for(int b=0;b<=R;b++){
      memset(nxt[b],0,m);
      for(int e=0;e<=2*b+1;e++){
        int prev=b-e/2;
        long long inv=1; for(int s=0;s<=e;s++) inv=(inv*inv2)%m;
        for(long long x=0;x<mp;x++) if(cur[prev][x]){
          long long y=((3*x+1)%m)*inv%m; nxt[b][y]=1;
        }
      }
    }
    unsigned char **t=cur; cur=nxt; nxt=t;
  }
  int j=0; /* bands j with least q: 3^(q-1) < 2^j <= 3^q */
  for(int b=0;b<=R;b++){
    long long c=0; for(long long x=0;x<pw[q];x++) c+=cur[b][x];
    printf("q %d r %d |R| %lld  mod3_ceiling %lld  fraction_of_mod3_ceiling %.4f\n",q,b,c,2*pw[q-1],(double)c/(2.0*pw[q-1]));
  }
  return 0;
}
