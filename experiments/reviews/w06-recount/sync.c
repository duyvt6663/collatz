// Shift-one synchronization of the shortcut map, by residue mod 2^h (reviewer B).
// For each a mod 2^h take n = a + 2^h*L, compare T^h(n) and T^h(n+1) and their odd counts.
// sign=+1: T(x)=(3x+1)/2 on odd; sign=-1: T(x)=(3x-1)/2 on odd (the 3n-1 control).
// Usage: sync sign hmin hmax
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
int main(int argc, char **argv) {
  int sg = atoi(argv[1]), h0 = atoi(argv[2]), h1 = atoi(argv[3]);
  for (int h = h0; h <= h1; h += 2) {
    long N = 1L << h, sync = 0, mergedDiffK = 0, unmerged = 0;
    i128 L = ((i128)1 << 52) + 777;
    for (long a = 0; a < N; a++) {
      i128 x = (i128)a + (i128)N * L, y = x + 1; int kx = 0, ky = 0;
      for (int j = 0; j < h; j++) {
        if (x & 1) { x = (3 * x + sg) / 2; kx++; } else x /= 2;
        if (y & 1) { y = (3 * y + sg) / 2; ky++; } else y /= 2;
      }
      if (x == y && kx == ky) sync++; else if (x == y) mergedDiffK++; else unmerged++;
    }
    double bad = (double)(N - sync) / N;
    printf("sign %+d h=%2d  unsynchronized %.5f  x sqrt(h) = %.4f  (merged with unequal odd count: %ld)\n",
           sg, h, bad, bad * sqrt((double)h), mergedDiffK);
  }
  return 0;
}
