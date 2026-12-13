// Is the two-sided filter the whole depth-20 test?  Sample random m in [2^72, 2^73) surviving both filters
// (direct integer tests), then search reverse trees (depth <= 20) hanging off each forward iterate T^j(m),
// j <= 20, for a value y < m with 3 !| y (a smaller failing value coprime to 3).  Usage: mixed samples seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static u128 M; static int S = 20;
static int dfs(u128 x, int d) {
  if (x < M) return x % 3 != 0;
  if (x % 3 == 0 || d == S) return 0;
  if (dfs(2 * x, d + 1)) return 1;
  if (x % 3 == 2 && dfs((2 * x - 1) / 3, d + 1)) return 1;
  return 0;
}
static uint64_t st;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
int main(int argc, char **argv) {
  long want = atol(argv[1]); st = strtoull(argv[2], 0, 10);
  long surv = 0, killed = 0, tried = 0;
  while (surv < want) {
    tried++;
    M = ((u128)1 << 72) | ((u128)(rnd() & 0xFF) << 64) | rnd();
    if (M % 3 == 0) continue;
    u128 x = M; int ok = 1;
    for (int j = 0; j < S; j++) { x = (x & 1) ? (3 * x + 1) / 2 : x / 2; if (x < M) { ok = 0; break; } }
    if (!ok) continue;
    if (dfs(2 * M, 1) || (M % 3 == 2 && dfs((2 * M - 1) / 3, 1))) continue;
    surv++;
    // mixed: reverse trees from forward iterates (other branch than the one leading back to m)
    x = M; int k = 0;
    for (int j = 1; j <= S && !k; j++) {
      u128 prev = x; x = (x & 1) ? (3 * x + 1) / 2 : x / 2;
      // predecessors of x other than prev
      u128 a = 2 * x; if (a != prev && dfs(a, 1)) k = 1;
      if (!k && x % 3 == 2) { u128 b = (2 * x - 1) / 3; if (b != prev && dfs(b, 1)) k = 1; }
    }
    killed += k;
  }
  printf("random candidates tried %ld, two-sided survivors %ld (%.4f%%), killed by mixed forward-then-back search %ld (%.1f%% of survivors)\n",
         tried, surv, 100.0 * surv / tried, killed, 100.0 * killed / surv);
  return 0;
}
