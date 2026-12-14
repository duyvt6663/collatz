/* For each input line "k budget r": is there a chain of k odd inverse moves y -> (2^t y - 1)/3 starting from an
   endpoint with residue r mod 3^k, total time <= budget?  Plain depth-first search, no tables. */
#include <stdio.h>
#include <string.h>
typedef unsigned __int128 u128;
static u128 P3[64];
static long long nodes;
static int route(u128 x, int k, int left) {
    nodes++;
    if (k == 0) return 1;
    if (k > left) return 0;
    int m = (int)(x % 3);
    if (m == 0) return 0;
    int t0 = (m == 2) ? 1 : 2;              /* 2^t x = 1 mod 3 */
    for (int t = t0; t + (k - 1) <= left; t += 2) {
        u128 y = ((x << t) - 1) / 3 % P3[k-1];
        if (route(y, k - 1, left - t)) return 1;
    }
    return 0;
}
static u128 parse(const char *s) { u128 v = 0; while (*s >= '0' && *s <= '9') v = v*10 + (*s++ - '0'); return v; }
int main(void) {
    P3[0] = 1; for (int i = 1; i < 64; i++) P3[i] = P3[i-1] * 3;
    int k, budget; char buf[128];
    while (scanf("%d %d %127s", &k, &budget, buf) == 3) {
        nodes = 0;
        int r = route(parse(buf), k, budget);
        printf("%d %lld\n", r, nodes);
    }
    return 0;
}
