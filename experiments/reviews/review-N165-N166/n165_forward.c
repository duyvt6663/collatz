// Exact R(X) statistics for every X in (Y,2Y] by forward iteration from every
// start x0 <= 2Y (any path to X with multiplier >= 1 starts at x0 <= X, N165).
// Each orbit is followed until it reaches 1 (then the multiplier is < 1 forever
// and the states stay in {1,2}).  Prints: histogram of |R(X)|, of the largest
// odd count in R(X), share with a tied maximum, histogram of the maximizer (a,n).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int argc, char **argv) {
    int e = atoi(argv[1]);
    uint64_t Y = 1ULL << e;
    int *cnt = calloc(Y, sizeof(int)), *maxa = calloc(Y, sizeof(int));
    int *ba = calloc(Y, sizeof(int)), *bn = calloc(Y, sizeof(int)), *nb = calloc(Y, sizeof(int));
    double L3 = log(3.0), L2 = log(2.0);
    for (uint64_t x0 = 1; x0 <= 2 * Y; ++x0) {
        uint64_t x = x0; int a = 0, n = 0;
        for (;;) {
            if (x > Y && x <= 2 * Y && a * L3 >= n * L2 - 1e-12) {
                uint64_t i = x - Y - 1;
                cnt[i]++;
                if (a > maxa[i]) maxa[i] = a;
                double s = a * L3 - n * L2, sb = ba[i] * L3 - bn[i] * L2;
                if (nb[i] == 0 || s > sb + 1e-12) { ba[i] = a; bn[i] = n; nb[i] = 1; }
                else if (a == ba[i] && n == bn[i]) nb[i]++;
            }
            if (x == 1) break;
            if (x & 1) { x = (3 * x + 1) / 2; a++; } else x /= 2;
            n++;
            if (x > (1ULL << 62)) { fprintf(stderr, "overflow\n"); return 1; }
        }
    }
    long hc[64] = {0}, hm[64] = {0}, ties = 0;
    for (uint64_t i = 0; i < Y; ++i) {
        hc[cnt[i] < 63 ? cnt[i] : 63]++; hm[maxa[i] < 63 ? maxa[i] : 63]++;
        if (nb[i] > 1) ties++;
    }
    printf("Y=2^%d\n|R| hist:", e);
    for (int i = 0; i < 64; ++i) if (hc[i]) printf(" %d:%.6f", i, (double)hc[i] / Y);
    printf("\nmax odd count tail Pr(>=k):");
    double acc = 0; double tl[64];
    for (int k = 63; k >= 0; --k) { acc += hm[k]; tl[k] = acc / Y; }
    for (int k = 0; k < 64; ++k) if (tl[k] > 0) printf(" %d:%.6f", k, tl[k]);
    printf("\ntied maximum share: %.6f\n", (double)ties / Y);
    return 0;
}
