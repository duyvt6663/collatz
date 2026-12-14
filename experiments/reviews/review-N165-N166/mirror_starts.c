// Sign test for N165 on the 3x-1 mirror T(x) = x/2 or (3x-1)/2.
// N165's long-case charge needs "every path to X with multiplier >= 1 starts at
// x0 <= X" (true for 3x+1 since corrections are >= 0).  Here we count, for X in
// (Y,2Y], paths with multiplier >= 1 whose start x0 exceeds 2Y, for starts up to M*2Y.
// Orbits stop on entering a mirror cycle ({1}, {5,7,10}, {17,...}).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static int incycle(uint64_t x) {
    static const uint64_t c[] = {1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34};
    for (int i = 0; i < 15; ++i) if (x == c[i]) return 1;
    return 0;
}
int main(int argc, char **argv) {
    int e = atoi(argv[1]); uint64_t M = atoll(argv[2]);
    uint64_t Y = 1ULL << e;
    double L3 = log(3.0), L2 = log(2.0);
    long above = 0, below = 0; double maxratio = 0; uint64_t wit = 0, witX = 0; int witn = 0;
    for (uint64_t x0 = 1; x0 <= M * 2 * Y; ++x0) {
        uint64_t x = x0; int a = 0, n = 0;
        for (;;) {
            if (n > 0 && x > Y && x <= 2 * Y && a * L3 >= n * L2) {
                if (x0 > 2 * Y) { above++; double r = (double)x0 / x; if (r > maxratio) { maxratio = r; wit = x0; witX = x; witn = n; } }
                else below++;
            }
            if (incycle(x) || n > 100000) break;
            if (x & 1) { x = (3 * x - 1) / 2; a++; } else x /= 2;
            n++;
        }
    }
    printf("mirror Y=2^%d starts<=%llu*2Y: paths into (Y,2Y] with multiplier>=1: start<=2Y %ld, start>2Y %ld\n", e, (unsigned long long)M, below, above);
    if (above) printf("largest start/target ratio %.3f: x0=%llu reaches X=%llu after %d steps\n", maxratio, (unsigned long long)wit, (unsigned long long)witX, witn);
    return 0;
}
