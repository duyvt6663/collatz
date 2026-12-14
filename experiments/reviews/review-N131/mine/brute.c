// Direct enumeration of every reversed gap word (1 = gap one, 0 = gap two) of n gaps with at most s ones.
// U = origin + Z + sum of left terms, V = ZV - sum of right terms (mod 2^64); the left part is the first
// prefix whose length j plus ones k reaches cut. e = (U>>26 - V>>26) mod 2^38; price as in N131.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t U64;
int n,cut,s; U64 origin,Z,ZV,term[70][70]; long base;
const long Q=1<<20; const int F=4096;
unsigned __int128 cost=0; U64 words=0;
long price(long e,int d){ if(e<31||e>F) return 0; long v=((16+8*d)*Q+e-2)/(e-1); if(v>Q)v=Q; v-=base; return v>0?v:0; }
void rec(int i,int k,int left,U64 u,U64 v){
  if(k>s) return;
  if(i==n){ words++; U64 e=((u>>26)-(v>>26))&((1ULL<<38)-1); int d=s-k; if(d>2)d=2; cost+=price((long)e,d); return; }
  int inleft = left && (i+k<cut);
  // gap two: count stays k
  U64 t2=term[i][k];
  if(inleft) rec(i+1,k,1,u+t2,v); else rec(i+1,k,0,u,v-t2);
  U64 t1=term[i][k+1];
  if(inleft) rec(i+1,k+1,1,u+t1,v); else rec(i+1,k+1,0,u,v-t1);
}
int main(int argc,char**argv){
  n=atoi(argv[1]);cut=atoi(argv[2]);s=atoi(argv[3]); base=atol(argv[4])*(Q/512);
  Z=strtoull(argv[5],0,0); ZV=strtoull(argv[6],0,0);
  FILE*f=fopen(argv[7],"r"); if(fscanf(f,"%llu",(unsigned long long*)&origin)!=1) return 1;
  for(int i=0;i<n;i++) for(int k=0;k<=i+1;k++) if(fscanf(f,"%llu",(unsigned long long*)&term[i][k])!=1) return 2;
  rec(0,0,1,origin+Z,ZV);
  printf("%llu %llu\n",(unsigned long long)words,(unsigned long long)cost);
}
