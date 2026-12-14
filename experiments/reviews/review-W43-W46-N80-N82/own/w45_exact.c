/* Exact |A_{k,j}| for W45 by enumerating all C(j,q) incoming words (own code).
   A_{k,j}: u in [L,2L), L=2^(k+j), u = -S mod 2^k, reached by a path of exactly j decisions with exactly
   q = ceil(j log3 2) odd ones, every state (incl. u and the oldest) in (B,u] and coprime to 3.
   Each word gives at most one u (CRT, modulus B 3^q >= L). usage: w45_exact k jmin jmax S */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef __int128 i128;
static int k,j,q,S; static u128 B,L,P3q; static uint8_t*bm; static long words,pass;
static int word[64];
static i128 md(i128 a,i128 m){a%=m;return a<0?a+m:a;}
static i128 inv(i128 a,i128 m){ i128 t=0,nt=1,r=m,nr=md(a,m); while(nr){i128 qq=r/nr,tmp=t-qq*nt;t=nt;nt=tmp;tmp=r-qq*nr;r=nr;nr=tmp;} return md(t,m);}
static i128 inv2j; static i128 invB;
static void leaf(i128 c){
  words++;
  /* u = c * 2^-j mod 3^q ; u = -S mod B */
  i128 r=md(md(c,P3q)*inv2j,P3q);
  /* u = L - S + B t, need (L - S + B t) = r mod 3^q */
  i128 t=md((r-((i128)L-S))%(i128)P3q*invB,P3q);
  i128 u=(i128)L-S+(i128)B*t; if(u<(i128)L) u+=(i128)B*P3q;
  if(u>=2*(i128)L) return;
  i128 num=((i128)u<<j)-c; if(num%(i128)P3q) {fprintf(stderr,"nonint\n");exit(1);}
  i128 v=num/(i128)P3q;
  for(int i=0;i<j;i++){
    if(v<=(i128)B || v>u || v%3==0) return;
    if((int)(v&1)!=word[i]) {fprintf(stderr,"parity\n");exit(1);}
    v=(v&1)?(3*v+S)/2:v/2;
  }
  if(v!=u){fprintf(stderr,"end\n");exit(1);}
  if(u%3==0) return;
  pass++; u128 idx=((u128)u-L)>>k; bm[idx>>3]|=1<<(idx&7);
}
static void dfs(int i,int ones,i128 c){
  if(i==j){ if(ones==q) leaf(c); return; }
  if(ones<q){ word[i]=1; dfs(i+1,ones+1,3*c+(i128)S*((i128)1<<i)); }
  if(j-i-1>=q-ones){ word[i]=0; dfs(i+1,ones,c); }
}
int main(int argc,char**argv){
  k=atoi(argv[1]); int jmin=atoi(argv[2]),jmax=atoi(argv[3]); S=atoi(argv[4]);
  for(j=jmin;j<=jmax;j++){
    q=0; P3q=1; while(P3q<((u128)1<<j)){P3q*=3;q++;}
    B=(u128)1<<k; L=B<<j;
    inv2j=inv((i128)1<<j,P3q); invB=inv((i128)B,P3q);
    size_t nb=((size_t)1<<j)/8+1; bm=calloc(nb,1); words=pass=0;
    dfs(0,0,0);
    long cnt=0; for(size_t i=0;i<nb;i++) cnt+=__builtin_popcount(bm[i]);
    double Cjq=exp(lgamma(j+1)-lgamma(q+1)-lgamma(j-q+1));
    printf("k %d S %+d j %d q %d C(j,q) %.0f words %ld passing %ld |A| %ld log2|A|/j %.4f |A|/C %.4f\n",k,S,j,q,Cjq,words,pass,cnt,cnt?log2((double)cnt)/j:0,cnt/Cjq);
    fflush(stdout); free(bm);
  }
}
