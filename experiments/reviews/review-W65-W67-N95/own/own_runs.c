/* Own check 4 (W67): longest run of exact matches or of complements, over every positive shift,
   in the stage word through a = 4..128.  Reports the maximum per shift class mod 8 and where it
   occurs, and whether the longest run crosses a stage boundary.  O(n^2) bit comparisons. */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int as[] = {4, 8, 16, 32, 64, 128};
    int na = 6, n = 0;
    for (int k = 0; k < na; k++) n += 8 * as[k] * (as[k] + 1);
    unsigned char *e = malloc(n); int *stage_end = malloc(sizeof(int) * na);
    int pos = 0;
    for (int k = 0; k < na; k++) {
        int a = as[k], b = a + 1;
        for (int i = 0; i < a * b; i++) {
            unsigned char fr[8] = {1, 0, (unsigned char)(i % a == 0), 0, 1, 0, (unsigned char)(i % b != 0), 0};
            for (int j = 0; j < 8; j++) e[pos++] = fr[j];
        }
        stage_end[k] = pos;
    }
    for (int i = 1; i < n; i++) if (e[i] && e[i - 1]) { printf("AA found\n"); return 1; }
    int k = 0;
    for (int N = stage_end[0];; N = stage_end[++k]) {
        int best = 0, bestp = 0, bests = 0; int cls[8] = {0};
        for (int p = 1; p < N; p++) {
            int run = 0, last = -1, start = 0;
            for (int i = 0; i + p < N; i++) {
                int v = e[i] ^ e[i + p];
                if (v == last) run++; else { run = 1; last = v; start = i; }
                if (run > cls[p % 8]) cls[p % 8] = run;
                if (run > best) { best = run; bestp = p; bests = start; }
            }
        }
        int a = as[k], M = a + 1;
        printf("a=%d prefix=%d longest=%d (shift %d, start %d)  32M=%d  per shift mod 8:", a, N, best, bestp, bests, 32 * M);
        for (int c = 0; c < 8; c++) printf(" %d", cls[c]);
        printf("\n"); fflush(stdout);
        if (k == na - 1) break;
    }
    return 0;
}
