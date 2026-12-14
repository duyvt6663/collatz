/* Independent census (review of W52/W53/N89): records of the coefficient stopping time
   tau(x) = first j with 3^A_j < 2^j, for the shortcut map T, all x in [1, N].
   Different method from W53's jump_scan.cpp: the comparison uses long double
   A*log2(3) < j (no integer threshold table) and the scan prints record, tau, A at tau,
   glide in standard Collatz steps (tau + A), and the residues mod 3, 8, 9.
   The smallest gap |A log2 3 - j| for A <= 2000 is printed so float error can be ruled out. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10);
    long double L3 = log2l(3.0L), gap = 1;
    for (int A = 1; A <= 2000; A++) { long double f = A * L3; long double g = fabsl(f - roundl(f)); if (g < gap) gap = g; }
    printf("min gap |A log2 3 - j| for A<=2000: %.3Le\n", gap);
    int best = 0;
    for (uint64_t x = 1; x <= N; x++) {
        uint64_t v = x; int A = 0, j = 0;
        for (;;) {
            j++;
            if (v & 1) { if (v > (UINT64_MAX - 1) / 3) { printf("overflow at %llu\n", (unsigned long long)x); return 1; } v = (3 * v + 1) >> 1; A++; }
            else v >>= 1;
            if (A * L3 < (long double)j) break;
            if (j > 5000) { printf("censored %llu\n", (unsigned long long)x); return 1; }
        }
        if (j > best) {
            best = j;
            printf("record x=%llu tau=%d A=%d glide(standard steps)=%d  x%%3=%d x%%8=%d x%%9=%d\n",
                   (unsigned long long)x, j, A, j + A, (int)(x % 3), (int)(x % 8), (int)(x % 9));
        }
    }
    return 0;
}
