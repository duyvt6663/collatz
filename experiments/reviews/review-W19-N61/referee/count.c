/* Independent DP for W19 deficits (referee). Reads tables.txt from tables.py.
 * State: (height H, score) where score = phi(h0) + raw cost so far.  The adjusted
 * cost at the end is score - phi(H_end).  Paths are pruned once score >= 2T, which
 * is safe because the final adjusted cost is then >= score - T >= T.
 * This differs from the author's forward (adjusted-cost pruning) and backflow
 * (backward raw budgets).  Counts in uint64, weighted sums in __int128.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static void p128(u128 x){char b[64];int i=63;b[i]=0;if(!x){printf("0");return;}while(x){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
int main(void){
  char tag[32];
  while (scanf("%31s", tag) == 1) {
    if (strcmp(tag, "CONFIG")) { fprintf(stderr, "bad tag %s\n", tag); return 1; }
    char label[32]; int n, T, Hmax, h0max, ncells;
    scanf("%31s %d %d %d %d %d", label, &n, &T, &Hmax, &h0max, &ncells);
    int NH = Hmax + 1, NS = 2 * T;
    long *phi = malloc(sizeof(long) * NH);
    scanf("%31s", tag); for (int h = 0; h < NH; h++) scanf("%ld", &phi[h]);
    uint64_t *cur = calloc((size_t)NH * NS, 8), *nxt = calloc((size_t)NH * NS, 8), *suf = calloc((size_t)(NH + 1) * NS, 8);
    long *cost = malloc(sizeof(long) * NH), *wt = malloc(sizeof(long) * NH);
    u128 F = 0; uint64_t maxstates = 0; u128 paths = 0;
    for (int c = 0; c < ncells; c++) {
      long z, w; scanf("%31s %ld %ld", tag, &z, &w);
      memset(cur, 0, (size_t)NH * NS * 8);
      for (int h = 0; h <= h0max; h++) cur[h * NS + phi[h]] += 1;   /* phi(h) < T */
      for (int j = 1; j <= n; j++) {
        int d; scanf("%31s %d", tag, &d);
        for (int H = 0; H < NH; H++) scanf("%ld", &cost[H]);
        /* suf[h][s] = sum_{h' >= h} cur[h'][s] */
        memset(suf + (size_t)NH * NS, 0, (size_t)NS * 8);
        for (int h = NH - 1; h >= 0; h--) for (int s = 0; s < NS; s++) suf[h * NS + s] = suf[(h + 1) * NS + s] + cur[h * NS + s];
        memset(nxt, 0, (size_t)NH * NS * 8);
        for (int H = 0; H < NH; H++) {
          /* reachable from h iff H <= h + d - 1, i.e. h >= H - d + 1 */
          int hmin = H - d + 1; if (hmin < 0) hmin = 0;
          long cH = cost[H];
          for (int s = 0; s + cH < NS; s++) { uint64_t v = suf[hmin * NS + s]; if (v) nxt[H * NS + s + cH] += v; }
        }
        uint64_t *t = cur; cur = nxt; nxt = t;
      }
      scanf("%31s", tag); for (int H = 0; H < NH; H++) scanf("%ld", &wt[H]);
      for (int H = 0; H < NH; H++) for (int s = 0; s < NS; s++) {
        uint64_t m = cur[H * NS + s]; if (!m) continue;
        long adj = s - phi[H];
        if (adj < T) { F += (u128)m * (u128)(T - adj) * (u128)wt[H]; paths += m; }
      }
    }
    printf("%s F=", label); p128(F); printf(" cheap_paths="); p128(paths); printf("\n");
    free(phi); free(cur); free(nxt); free(suf); free(cost); free(wt);
  }
  return 0;
}
