/* Reduced-scale independent check of W111: plain shortcut iteration of every start 1..2^(4d),
   counting consecutive triples with parity words 1110 or 1101 and an odd state after each. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv) {
    int d = atoi(argv[1]);
    unsigned long long lim = 1ULL << (4*d);
    long long hist[64] = {0};
    for (unsigned long long s = 1; s <= lim; s++) {
        u128 x = s; int n = 0;
        for (;;) {
            int w = 0;
            for (int j = 0; j < 4; j++) { int b = x & 1; w = 2*w + b; x = b ? (3*x + 1)/2 : x/2; }
            if ((w != 14 && w != 13) || !(x & 1)) break;
            n++;
        }
        if (n >= d) hist[n]++;
    }
    for (int n = d; n < 64; n++) if (hist[n]) printf("%d %lld\n", n, hist[n]);
    return 0;
}
