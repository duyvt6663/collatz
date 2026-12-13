// Prime-centred blocks for 3n+1 (sign +1) and the 3n-1 control (sign -1), ordinary map (reviewer B).
// For each n <= N+r: destination = orbit minimum (3n+1: 1; 3n-1: 1, 5 or 17) and the ordinary time of the
// first visit to it.  A prime p has a good r-block if every start in [p-r, p+r] has the same destination and
// the same first-visit time (hence the same odd count too).  Usage: control sign N
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
  int sg = atoi(argv[1]); long N = atol(argv[2]); const int RMAX = 8;
  long M = N + RMAX + 1;
  uint8_t *dest = malloc(M); uint32_t *t = malloc(4 * M); uint8_t *comp = calloc(M, 1);
  for (long n = 1; n < M; n++) {
    unsigned __int128 x = n; uint32_t s = 0;
    for (;;) {
      if (x == 1) { dest[n] = 1; break; }
      if (sg < 0 && x == 5) { dest[n] = 5; break; }
      if (sg < 0 && x == 17) { dest[n] = 17; break; }
      x = (x & 1) ? 3 * x + sg : x / 2; s++;
      if (s > 100000) { fprintf(stderr, "no destination for %ld\n", n); return 1; }
    }
    t[n] = s;
  }
  for (long i = 2; i * i < M; i++) if (!comp[i]) for (long j = i * i; j < M; j += i) comp[j] = 1;
  int rs[] = {1, 2, 3, 5, 8};
  int ds[] = {1, 5, 17};
  for (int di = 0; di < (sg < 0 ? 3 : 1); di++) {
    int d = ds[di]; long np = 0;
    for (long p = 2; p <= N; p++) if (!comp[p] && dest[p] == d) np++;
    printf("sign %+d N=%ld dest %2d: %ld primes", sg, N, d, np);
    for (int ri = 0; ri < 5; ri++) {
      int r = rs[ri]; long good = 0, tot = 0;
      for (long p = 2; p <= N; p++) {
        if (comp[p] || p - r < 1) continue;
        if (dest[p] != d) continue;
        tot++;
        int ok = 1;
        for (long q = p - r; q <= p + r; q++) if (dest[q] != d || t[q] != t[p]) { ok = 0; break; }
        good += ok;
      }
      printf(" | r=%d good %.4f", r, tot ? (double)good / tot : 0.0);
    }
    printf("\n");
  }
  return 0;
}
