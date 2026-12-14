/* Independent count of W40's ternary residue sets R_{q,r}: for EVERY list of q even-run
   lengths (e_1..e_q), e_i in 0..2r+1, sum floor(e_i/2) <= r, build a real integer x whose
   parity word is  1 0^e_1 1 0^e_2 ... 1 0^e_q 1 (bit-by-bit lifting; the last 1 is u), run the map forward,
   check the word, and record u = T^{q+sum e}(x) mod 3^q. A second lift x + 2^L (L = word length) must give
   the same residue. 'bad' counts parity mismatches, an even u, or lifts that disagree. Counts distinct residues with a byte map. Usage: residues_int q r sign */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int q, r, sgn; static long long m3; static unsigned char *seen;
static long long words = 0, bad = 0;
static int e[64];
static u128 T(u128 v){ return (v & 1) ? (3*v + (sgn>0?1:0) - (sgn<0?1:0))/2 : v/2; }
static void leaf(void){
  int L = 0; unsigned char w[256];
  for(int i=0;i<q;i++){ w[L++]=1; for(int j=0;j<e[i];j++) w[L++]=0; }
  w[L++]=1;   /* the endpoint u itself is odd: it starts the next group */
  /* lift: x mod 2^L with parity word w (for 3x-1 the lifting rule is the same) */
  u128 x = 0;
  for(int i=0;i<L;i++){
    u128 v = x; for(int s=0;s<i;s++) v = T(v);
    if((int)(v & 1) != w[i]) x += ((u128)1) << i;
  }
  if(x == 0) x += ((u128)1) << L;            /* keep x positive */
  long long res[2];
  for(int lift=0; lift<2; lift++){
    u128 v = x + (lift ? ((u128)1) << L : 0);
    for(int i=0;i<L-1;i++){ if((int)(v&1)!=w[i]) bad++; v = T(v); }
    if(!(v & 1)) bad++;   /* u odd */
    res[lift] = (long long)(v % (u128)m3);
  }
  if(res[0]!=res[1]) bad++;
  seen[res[0]] = 1; words++;
}
static void rec(int i, int left){
  if(i==q){ leaf(); return; }
  for(int ee=0; ee<=2*r+1; ee++){ if(ee/2>left) break; e[i]=ee; rec(i+1, left-ee/2); }
}
int main(int argc,char**argv){
  q=atoi(argv[1]); r=atoi(argv[2]); sgn=argc>3?atoi(argv[3]):1;
  m3=1; for(int i=0;i<q;i++) m3*=3;
  seen=calloc(m3,1);
  rec(0,r);
  long long cnt=0, mod3zero=0; for(long long i=0;i<m3;i++) if(seen[i]){ cnt++; if(i%3==0) mod3zero++; }
  printf("sign %+d q %d r %d words %lld distinct %lld bad %lld residues_divisible_by_3 %lld\n", sgn,q,r,words,cnt,bad,mod3zero);
  return 0;
}
