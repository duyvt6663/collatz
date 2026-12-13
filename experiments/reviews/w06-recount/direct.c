// Independent brute-force check of the W06 depth-S filter on actual large integers (reviewer B).
// Forward: for each a mod 2^S, m = a + 2^S*L (m > 2^71); iterate T S times; eliminated if some value < m.
// Backward: for each a mod 3^K, m = a + 3^K*L (m > 2^71); search the reverse tree of T to depth S;
//   eliminated if 3 | m or some predecessor y < m has 3 !| y.  No slope or modulus theory is used.
// Usage: direct S K L_shift   (cc -O2 -o direct direct.c)
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static u128 M; static int S;
static int dfs(u128 x, int d) {           // 1 if a smaller predecessor coprime to 3 exists below this node
  if (x < M) return x % 3 != 0;
  if (x % 3 == 0) return 0;               // only doublings from here: all multiples of 3
  if (d == S) return 0;
  if (dfs(2 * x, d + 1)) return 1;
  if (x % 3 == 2 && dfs((2 * x - 1) / 3, d + 1)) return 1;
  return 0;
}
int main(int argc, char **argv) {
  S = atoi(argv[1]); int K = atoi(argv[2]); int sh = atoi(argv[3]);
  u128 L = ((u128)1 << sh) + 12345;
  long fsurv = 0, N2 = 1L << S;
  for (long a = 0; a < N2; a++) {
    u128 m = (u128)a + ((u128)N2) * L, x = m; int ok = 1;
    for (int j = 0; j < S; j++) { x = (x & 1) ? (3 * x + 1) / 2 : x / 2; if (x < m) { ok = 0; break; } }
    fsurv += ok;
  }
  long N3 = 1; for (int i = 0; i < K; i++) N3 *= 3;
  long bsurv = 0;
  for (long a = 0; a < N3; a++) {
    M = (u128)a + ((u128)N3) * L;
    if (M % 3 == 0) continue;
    int dead = 0;
    if (dfs(2 * M, 1)) dead = 1;
    else if (M % 3 == 2 && dfs((2 * M - 1) / 3, 1)) dead = 1;
    bsurv += !dead;
  }
  printf("S=%d forward %ld/%ld  backward %ld/%ld (mod 3^%d, L=2^%d+12345)\n", S, fsurv, N2, bsurv, N3, K, sh);
  return 0;
}
