/* Independent brute force for W104 at reduced scale: for every seed x <= LIMIT, iterate the
   shortcut map step by step and count how many consecutive blocks O^p E O E E (p >= 9) it starts.
   Only x with x+1 divisible by 2^9 can start a block; all others count as 0 blocks. */
#include <stdio.h>
#include <stdlib.h>
#ifndef SIGN
#define SIGN 1
#endif
typedef unsigned __int128 u128;
/* SIGN=-1 gives the 3n-1 mirror: odd x -> (3x-1)/2; a mirror block starts at x with x-1 divisible by 2^9 */
static int blocks(u128 x){
  int q = 0;
  for(;;){
    int p = 0;
    while (x & 1) { x = (3*x+SIGN)/2; p++; }
    if (p < 9) return q;
    int pat[4] = {0,1,0,0};
    for (int i = 0; i < 4; i++){
      if ((int)(x & 1) != pat[i]) return q;
      x = (x & 1) ? (3*x+SIGN)/2 : x/2;
    }
    q++;
  }
}
int main(int argc, char **argv){
  unsigned long long limit = strtoull(argv[1], 0, 10);
  unsigned long long cnt[16] = {0};
  unsigned long long first[16] = {0};
  for (unsigned long long x = (SIGN == 1 ? 511 : 513); x <= limit; x += 512){
    int q = blocks(x);
    for (int j = 1; j <= q; j++){ cnt[j]++; if (!first[j]) first[j] = x; }
  }
  printf("limit %llu\n", limit);
  for (int j = 1; j < 16 && cnt[j]; j++) printf("%d %llu %llu\n", j, cnt[j], first[j]);
  return 0;
}
