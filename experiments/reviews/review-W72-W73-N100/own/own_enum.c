// Independent replay of the W72 nested-survivor histogram.
// Different method from nested72.cpp: the start of each legal word is computed from the closed form
// R_d = sum e_i 8^i 9^(-i-1) mod 8^d (W73 section 3), and the endpoint is obtained by replaying all d
// steps from that start (checking each letter), not by the digit-lifting update.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 U;
#define DEPTH 38
static U c[DEPTH];             // 8^i * 9^(-i-1) mod 2^128
static int word[DEPTH];
// histogram: index by d, last, code (code < 2^16 at these widths)
#define MAXCODE (1u<<16)
static uint64_t *cnt; static U *least;
static void pr(U v){ char b[50]; int k=49; b[k]=0; if(!v){putchar('0');return;} while(v){b[--k]='0'+(int)(v%10); v/=10;} fputs(b+k,stdout); }
static void leaf(int d, U R){
  U mask = (((U)1)<<(3*d)) - 1;
  U x = R & mask;
  U start = x;
  if (start < 2) return;
  int prev = -1;
  for (int i=0;i<d;i++){                // replay the d letters from the start itself
    int e = (int)(x & 7);
    if (e != word[i]) { fprintf(stderr,"replay mismatch\n"); exit(1); }
    if (prev==1 && e==1) { fprintf(stderr,"AA\n"); exit(1); }
    if (x > (~(U)0)/9) { fprintf(stderr,"overflow\n"); exit(1); }
    x = (9*x - e)/8; prev = e;
  }
  unsigned code = 1;
  for(;;){
    int e = (int)(x & 7);
    if (e>1 || (prev==1 && e==1)) break;
    if (x > (~(U)0)/9 || code >= MAXCODE/2) { fprintf(stderr,"overflow2\n"); exit(1); }
    code = 2*code + e; x = (9*x - e)/8; prev = e;
  }
  size_t k = ((size_t)d*2 + word[d-1])*MAXCODE + code;
  if (!cnt[k] || start < least[k]) least[k] = start;
  cnt[k]++;
}
static void dfs(int i, int last, U R){
  if (i>=2) leaf(i, R);
  if (i==DEPTH) return;
  for (int e=0;e<=1;e++){
    if (e==1 && last==1) continue;
    word[i]=e;
    dfs(i+1, e, R + (e ? c[i] : 0));
  }
}
int main(void){
  U inv9 = 1; for(int t=0;t<8;t++) inv9 = inv9*(2 - 9*inv9);   // Newton: 9*inv9 = 1 mod 2^128
  if ((U)(9*inv9) != 1) { fprintf(stderr,"inv\n"); return 1; }
  U p8 = 1, p = inv9;
  for (int i=0;i<DEPTH;i++){ c[i] = p8*p; p8 *= 8; p *= inv9; }
  cnt = calloc((size_t)(DEPTH+1)*2*MAXCODE, sizeof *cnt);
  least = calloc((size_t)(DEPTH+1)*2*MAXCODE, sizeof *least);
  dfs(0, 0, 0);
  for (int d=2; d<=DEPTH; d++) for (int b=0;b<2;b++) for (unsigned k=0;k<MAXCODE;k++){
    size_t idx = ((size_t)d*2+b)*MAXCODE + k;
    if (cnt[idx]) { printf("%d %d %u %llu ", d, b, k, (unsigned long long)cnt[idx]); pr(least[idx]); putchar('\n'); }
  }
  return 0;
}
