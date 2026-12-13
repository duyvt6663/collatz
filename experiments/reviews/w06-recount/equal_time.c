// Fraction of n in a window [X, X+W) with the same ordinary 3n+1 total stopping time as n+1 (reviewer B).
// If neighbours synchronized for all but O(1/sqrt(log X)) of n before reaching 1, this fraction would tend to 1.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static long tst(u128 x) { long s = 0; while (x != 1) { x = (x & 1) ? 3 * x + 1 : x / 2; s++; } return s; }
int main(void) {
  long W = 2000000;
  for (int e = 10; e <= 60; e += 10) {
    u128 X = (u128)1 << e; long eq = 0; long prev = tst(X);
    for (long i = 1; i <= W; i++) { long c = tst(X + i); eq += (c == prev); prev = c; }
    printf("X=2^%d: fraction of n with t(n)=t(n+1): %.4f\n", e, (double)eq / W);
  }
  return 0;
}
