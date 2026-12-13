// Collatz records up to a bound: delay records (total stopping time) and path records (orbit maximum).
// Build: cc -O2 -o collatz tools/collatz.c    Run: ./collatz 100000000
// Uses unsigned __int128 for orbit values, so overflow cannot occur below 2^64 starting values in practice;
// it aborts if an orbit value would exceed 2^127.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef unsigned __int128 u128;

static void print_u128(u128 x) {
  char buf[48]; int i = 47; buf[i] = 0;
  if (x == 0) { putchar('0'); return; }
  while (x) { buf[--i] = '0' + (int)(x % 10); x /= 10; }
  fputs(buf + i, stdout);
}

int main(int argc, char **argv) {
  uint64_t limit = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000ULL;
  const u128 cap = ((u128)1) << 126;
  uint64_t best_delay = 0; u128 best_peak = 0;
  printf("kind\tn\tvalue\n");
  for (uint64_t n = 1; n <= limit; n++) {
    u128 x = n, peak = n; uint64_t steps = 0;
    while (x != 1) {
      x = (x & 1) ? 3 * x + 1 : x >> 1;
      if (x > peak) peak = x;
      if (x > cap) { fprintf(stderr, "overflow guard at n=%llu\n", (unsigned long long)n); return 2; }
      steps++;
    }
    if (steps > best_delay) { best_delay = steps; printf("delay\t%llu\t%llu\n", (unsigned long long)n, (unsigned long long)steps); }
    if (peak > best_peak) { best_peak = peak; printf("peak\t%llu\t", (unsigned long long)n); print_u128(peak); putchar('\n'); }
  }
  return 0;
}
