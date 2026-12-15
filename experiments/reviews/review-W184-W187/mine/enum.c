/* Independent enumeration of positive starts z <= X completing n rounds of
   8Z' = 9Z + b (b = 0,1)   [sign=+1]   or the mirror 8Z' = 9Z - b  [sign=-1].
   Method: base-8 digit-by-digit lifting (DFS). Legality of the first j rounds depends only
   on z mod 8^j; the j-th iterate of r + t*8^j is Z_j(r) + 9^j t, and 9^j = 1 mod 8, so each
   level admits exactly two digits t. Once 8^j > X the residue is the start itself.
   Usage: enum n X_expr sign   where X = 128*4^n if X_expr = "big", 4^n if "small". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef __int128 i128;
static int n, sgn, j0; static u128 X, P8[64], P9[64];
static u128 found[100000]; static int life[100000]; static long nf=0;
static void pr(u128 v){char b[64];int i=63;b[i]=0;if(!v){putchar('0');return;}while(v){b[--i]='0'+(int)(v%10);v/=10;}fputs(b+i,stdout);}
static int legal(u128 Z,int *b){int m=(int)(Z&7); if(sgn>0){ if(m==0){*b=0;return 1;} if(m==7){*b=1;return 1;} return 0;} else { if(m==0){*b=0;return 1;} if(m==1){*b=1;return 1;} return 0;} }
static u128 step(u128 Z,int b){ return sgn>0 ? (9*Z+b)/8 : (9*Z-b)/8; }
static void leaf(u128 z,u128 Z,int j){
  if(z==0||z>X) return;
  int b, t=j;
  while(t<400 && legal(Z,&b)){ Z=step(Z,b); t++; }
  if(t<n) return;
  found[nf]=z; life[nf]=t; nf++;
}
static void dfs(int j,u128 r,u128 Zj){
  if(j==j0){ leaf(r,Zj,j); return; }
  for(int t=0;t<8;t++){
    u128 Z=Zj+P9[j]*(u128)t; int b;
    if(!legal(Z,&b)) continue;
    dfs(j+1, r+P8[j]*(u128)t, step(Z,b));
  }
}
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
int main(int c,char**v){
  n=atoi(v[1]); sgn=atoi(v[3]);
  P8[0]=P9[0]=1; for(int i=1;i<64;i++){P8[i]=P8[i-1]*8;P9[i]=P9[i-1]*9;}
  X=((u128)1)<<(2*n); if(!strcmp(v[2],"big")) X<<=7;
  j0=0; while(P8[j0]<=X) j0++;   /* smallest j with 8^j > X */
  if(j0>n) j0=n;   /* tiny n: then residues mod 8^n, and z = r + k 8^n handled below */
  if(P8[j0]<=X){ fprintf(stderr,"n too small for this method\n"); return 1; }
  dfs(0,0,0);
  /* sort by start */
  for(long i=0;i<nf;i++) for(long k=i+1;k<nf;k++) if(found[k]<found[i]){u128 tz=found[i];found[i]=found[k];found[k]=tz;int tl=life[i];life[i]=life[k];life[k]=tl;}
  long small=0; int mx=0; u128 zmx=0; u128 four=((u128)1)<<(2*n);
  for(long i=0;i<nf;i++){ if(found[i]<=four) small++; if(life[i]>mx){mx=life[i];zmx=found[i];} }
  printf("n=%d sign=%d X=%s count=%ld count_le_4^n=%ld maxlife=%d at ",n,sgn,v[2],nf,small,mx); pr(zmx); printf(" min=");
  if(nf) pr(found[0]); printf("\n");
  for(int L=n; L<=mx && L<n+6; L++){ for(long i=0;i<nf;i++) if(life[i]>=L){ printf("  min_start_with_%d_rounds ",L); pr(found[i]); printf("\n"); break; } }
  if(getenv("LIST")) for(long i=0;i<nf;i++){ pr(found[i]); printf(" %d\n",life[i]); }
  return 0;
}
