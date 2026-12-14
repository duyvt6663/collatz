/* Referee: independent check of W98's first forbidden gap words.
   For every forward gap word in {1,2}^k (k <= 17) build an actual odd start u realizing its
   parity vector by 2-adic lifting, run it forward to X, then search the backward predecessor
   tree of the actual integer X for a route with k odd steps in at most (time - 1) steps.
   No residue formula and no offset recurrence. Compile: cc -O2 -o w98_words w98_words.c  (add -DSIGN=-1 for the 3n-1 mirror) */
#include <stdio.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#ifndef SIGN
#define SIGN 1
#endif
static u128 T(u128 x){ return (x & 1) ? (SIGN > 0 ? (3*x+1)/2 : (3*x-1)/2) : x/2; }
static long long nodes = 0;
static int dfs(u128 x, int need, int left){
    nodes++;
    if (need == 0) return 1;
    if (need > left) return 0;
    int r = (int)(x % 3);
    if (r == 0) return 0;                  /* multiples of 3 have only even predecessors */
    if (SIGN > 0 && r == 2 && dfs((2*x-1)/3, need-1, left-1)) return 1;   /* odd predecessor */
    if (SIGN < 0 && r == 1 && dfs((2*x+1)/3, need-1, left-1)) return 1;   /* mirror: (2x+1)/3 */
    return dfs(2*x, need, left-1);         /* even predecessor */
}
static void print_u128(u128 v){ char b[50]; int i=49; b[i]=0; do { b[--i]='0'+(int)(v%10); v/=10; } while(v); printf("%s", b+i); }
int main(void){
    for (int k = 1; k <= 17; k++){
        long long bad = 0;
        for (long m = 0; m < (1L<<k); m++){
            int g[32], bits[64], t = 0;
            for (int i = 0; i < k; i++){ g[i] = 1 + ((m>>i)&1); bits[t++] = 1; for (int z = 1; z < g[i]; z++) bits[t++] = 0; }
            u128 u = 1;
            for (int j = 1; j < t; j++){
                u128 y = u; for (int i = 0; i < j; i++) y = T(y);
                if ((int)(y & 1) != bits[j]) u += ((u128)1) << j;
            }
            u128 y = u; for (int i = 0; i < t; i++){ if ((int)(y&1) != bits[i]) { printf("lift failed\n"); return 2; } y = T(y); }
            u128 X = y;
            if (dfs(X, k, t-1)){
                bad++;
                if (k == 16){ printf("k=16 forbidden (forward gaps) "); for (int i = 0; i < k; i++) printf("%d", g[i]); printf("  start "); print_u128(u); printf("  endpoint "); print_u128(X); printf("  time %d\n", t); }
            }
        }
        printf("k=%d words=%ld with a faster route: %lld\n", k, 1L<<k, bad);
        fflush(stdout);
    }
    printf("backward nodes visited: %lld\n", nodes);
    return 0;
}
