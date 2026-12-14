// Counts legal 24-gap lists (24 odd inputs, odd start) of each total length t <= TMAX
// at X0 = 184775702690, to test N166's bound "at most 5*2^(t-37) starts" for t >= 60.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 W;
static long long hist[128];
static int TMAX;
static void visit(W y, int d, int t) {
    if (d == 24) { hist[t]++; return; }
    int r = (int)(y % 3);
    if (r == 0) return;
    for (int g = (r == 2 ? 1 : 2); t + g + (23 - d) <= TMAX; g += 2) {
        W z = ((y << g) - 1) / 3;
        visit(z, d + 1, t + g);
    }
}
int main(int argc, char **argv) {
    TMAX = atoi(argv[1]);
    visit((W)184775702690ULL, 0, 0);
    for (int t = 0; t <= TMAX; ++t) if (hist[t]) {
        double b = 5.0; for (int i = 37; i < t; ++i) b *= 2;
        printf("t=%d count=%lld%s\n", t, hist[t], t >= 60 ? (hist[t] <= b ? "  <= 5*2^(t-37)" : "  EXCEEDS 5*2^(t-37)") : "");
    }
    return 0;
}
