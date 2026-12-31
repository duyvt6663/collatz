/* cover_slab.c: the cover used by the packed sieve of Collatz/PackedSieve.lean, Collatz/PackedCover.lean and
   Collatz/PackedCoverFrom.lean for the range from 2^K0 to 2^K, the range below 2^K0 being verified already.
   usage: cover_slab K0 K F1 F2 EL KG CAPW [first last]
   A node is closed by the direct test or by one of the twelve class-level joins. A leaf (open node 2 + F1 + F2
   levels down) has 2^E members below 2^K, E = K - 2 - F1 - F2, split by q mod 3 into three classes. A class whose
   starts are 2 mod 3 needs no run. The members of a class are r2 + td2 * j; those with j < J = (2^K0 - r2) / td2
   are below 2^K0 and need no run. A run has 2^EL lanes; lane i follows the C consecutive members of its class
   from J + (b * 2^EL + i) * C on, where b numbers the R runs of a class and C is the least block length with
   3 * (J + R * 2^EL * C) >= 2^E for every class below the node of level one. A run is a number of groups. In a
   group every lane whose value is below the start of the member it follows moves to its next member, then every
   lane takes KG steps. So a member is done at the first group, after the one that loaded it, at whose beginning
   its iterate is below its start; the first member of a lane is loaded before the first group. A run needs one
   group more than its slowest lane. For every node of level one the least R is chosen for which
   (14 + 6 KG) * groups <= CAPW for each run below it.
   Output: "U <path1> <C> <R> <leaves>" then per leaf "L <path2>" followed by 3 * R numbers of groups, class by
   class, zeros for a class that needs no run. The largest bit length of a value at the beginning of a group goes
   to stderr: the lanes need that many bits plus KG + 1. With first and last only the nodes of level one numbered
   first to last - 1 are worked out, so that several processes can share the work; their outputs are then
   concatenated in order. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef struct { u128 r, two_d, tr, p3; } node;
static int RULES;
static node child(node s, int b) {
    node c; c.two_d = s.two_d << 1;
    u128 t = b ? s.tr + s.p3 : s.tr;
    c.r = b ? s.r + s.two_d : s.r;
    if ((t & 1) == 0) { c.tr = t >> 1; c.p3 = s.p3; } else { c.tr = (3 * t + 1) >> 1; c.p3 = 3 * s.p3; }
    return c;
}
static int closed(node s) {
    if (s.p3 <= s.two_d && s.tr + 1 <= s.r) return 1;
    if (!RULES) return 0;
    if (2 * s.p3 <= 3 * s.two_d && 2 * s.tr <= 3 * s.r && s.tr % 3 == 2) return 1;
    if (4 * s.p3 <= 9 * s.two_d && 4 * s.tr <= 9 * s.r + 4 && s.tr % 9 == 8) return 1;
    if (8 * s.p3 <= 9 * s.two_d && 8 * s.tr <= 9 * s.r + 4 && s.tr % 9 == 4) return 1;
    if (s.p3 % 27 == 0) {
        if (8 * s.p3 <= 27 * s.two_d && 8 * s.tr <= 27 * s.r + 18 && s.tr % 27 == 26) return 1;
        if (16 * s.p3 <= 27 * s.two_d && 16 * s.tr <= 27 * s.r + 18 && s.tr % 27 == 13) return 1;
        if (16 * s.p3 <= 27 * s.two_d && 16 * s.tr <= 27 * s.r + 22 && s.tr % 27 == 20) return 1;
    }
    if (s.p3 % 81 == 0) {
        unsigned m = (unsigned)(s.tr % 81);
        if (16 * s.p3 <= 81 * s.two_d && 16 * s.tr <= 81 * s.r + 64 && m == 80) return 1;
        if (32 * s.p3 <= 81 * s.two_d && 32 * s.tr <= 81 * s.r + 64 && (m == 20 || m == 40 || m == 71)) return 1;
        if (64 * s.p3 <= 81 * s.two_d && 64 * s.tr <= 81 * s.r + 72 && (m == 10 || m == 76)) return 1;
    }
    return 0;
}
static int bits(u128 v) { int b = 0; while (v) { b++; v >>= 1; } return b; }
/* open nodes f levels below s, in the order of Lean's openPaths: all of child 0 first, then child 1 */
static uint64_t *out; static node *outn; static size_t nout, cap;
static void open_paths(int f, node s, uint64_t pre, int depth) {
    if (closed(s)) return;
    if (f == 0) {
        if (nout == cap) { cap = cap ? 2 * cap : 1024; out = realloc(out, cap * sizeof *out); outn = realloc(outn, cap * sizeof *outn); }
        out[nout] = pre; outn[nout] = s; nout++; return;
    }
    open_paths(f - 1, child(s, 0), pre, depth + 1);
    open_paths(f - 1, child(s, 1), pre | ((uint64_t)1 << depth), depth + 1);
}
static int bitlen(u128 y) { int b = 0; while (y) { b++; y >>= 1; } return b; }
int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: cover_slab K0 K F1 F2 EL KG CAPW [first last]\n"); return 2; }
    int K0 = atoi(argv[1]), K = atoi(argv[2]), F1 = atoi(argv[3]), F2 = atoi(argv[4]), EL = atoi(argv[5]), KG = atoi(argv[6]); long CAPW = atol(argv[7]);
    size_t first = argc > 9 ? (size_t)atol(argv[8]) : 0, last = argc > 9 ? (size_t)atol(argv[9]) : (size_t)-1;
    u128 B0 = (u128)1 << K0;
    int E = K - 2 - F1 - F2; RULES = 1;
    uint64_t L = (uint64_t)1 << EL, Q = (uint64_t)1 << E;
    long GCAP = CAPW / (14 + 6 * KG);
    node root = { 3, 4, 8, 9 };
    open_paths(F1, root, 0, 0);
    size_t n1 = nout; uint64_t *p1 = out; node *s1 = outn; out = NULL; outn = NULL; cap = 0;
    fprintf(stderr, "K0 %d K %d F1 %d F2 %d E %d lanes 2^%d, %d steps per group, at most %ld groups per run: %zu open nodes at level one\n", K0, K, F1, F2, E, EL, KG, GCAP, n1);
    unsigned long long runs = 0, groups = 0, leavesT = 0, deadc = 0, need = 0; long gmax = 0; int maxbits = 0; int rd[64] = {0};
    for (size_t a = first; a < n1 && a < last; a++) {
        nout = 0; open_paths(F2, s1[a], 0, 0);
        size_t nl = nout; uint64_t *pl = malloc((nl + 1) * sizeof *pl); node *sl = malloc((nl + 1) * sizeof *sl);
        for (size_t j = 0; j < nl; j++) { pl[j] = out[j]; sl[j] = outn[j]; }
        long *S = NULL; uint64_t R, C = 0; unsigned short *t = NULL; int mbA = 0; unsigned long long ndA = 0;
        uint64_t needmax = 0;
        for (size_t j = 0; j < nl; j++) for (int rho = 0; rho < 3; rho++) {
            node s = sl[j]; u128 r2 = s.r + s.two_d * (u128)rho, td2 = 3 * s.two_d;
            if (r2 % 3 == 2) continue;
            if (r2 > B0) { fprintf(stderr, "a class starts above 2^K0\n"); return 3; }
            uint64_t J = (uint64_t)((B0 - r2) / td2), goal = (Q + 2) / 3, nd = goal > J ? goal - J : 0;
            if (nd > needmax) needmax = nd;
        }
        if (needmax == 0) needmax = 1;
        for (R = 1; ; R++) {
            C = (needmax + R * L - 1) / (R * L);
            uint64_t tot = R * L * C, ext = tot + (uint64_t)GCAP + 1;
            free(S); S = calloc(nl * 3 * R + 1, sizeof *S); free(t); t = malloc(ext * sizeof *t);
            long worst = 0; mbA = 0; ndA = 0;
            for (size_t j = 0; j < nl; j++) for (int rho = 0; rho < 3; rho++) {
                node s = sl[j]; u128 r2 = s.r + s.two_d * (u128)rho, td2 = 3 * s.two_d, tr2 = s.tr + s.p3 * (u128)rho, p32 = 3 * s.p3;
                if (r2 % 3 == 2) continue;
                uint64_t J = (uint64_t)((B0 - r2) / td2);
                for (uint64_t q = 0; q < ext; q++) {
                    u128 n = r2 + td2 * (J + q), v = tr2 + p32 * (J + q); int g = 0, first_done = (q < tot && q % C == 0 && v < n);
                    do { int b = bitlen(v); if (b > mbA) mbA = b;
                         for (int c = 0; c < KG; c++) v = (v & 1) ? (3 * v + 1) >> 1 : v >> 1;
                         g++; } while (v >= n);
                    t[q] = (unsigned short)(first_done ? 0 : g);
                }
                for (uint64_t b = 0; b < R; b++) { long mx = 0;
                    for (uint64_t i = 0; i < L; i++) { long x = 0; const unsigned short *p = t + (b * L + i) * C; for (uint64_t c = 0; c < C; c++) x += p[c]; if (x > mx) mx = x; ndA += x; }
                    S[(j * 3 + rho) * R + b] = mx + 1; if (mx + 1 > worst) worst = mx + 1; }
            }
            if (worst <= GCAP || C == 1) break;
        }
        rd[R < 63 ? R : 63]++; if (mbA > maxbits) maxbits = mbA; need += ndA;
        printf("U %llu %llu %llu %zu\n", (unsigned long long)p1[a], (unsigned long long)C, (unsigned long long)R, nl);
        for (size_t j = 0; j < nl; j++) {
            printf("L %llu", (unsigned long long)pl[j]);
            for (uint64_t x = 0; x < 3 * R; x++) { long v = S[j * 3 * R + x]; printf(" %ld", v); if (v) { runs++; groups += v; if (v > gmax) gmax = v; } }
            for (int rho = 0; rho < 3; rho++) if ((sl[j].r + sl[j].two_d * (u128)rho) % 3 == 2) deadc++;
            printf("\n");
        }
        leavesT += nl; free(S); free(t); free(pl); free(sl);
    }
    fprintf(stderr, "leaves %llu, classes skipped %llu, runs %llu, groups %llu (mean %.0f, max %ld), steps %llu, operations on packed numbers %.3e, use %.0f%%\n",
        leavesT, deadc, runs, groups, runs ? (double)groups / runs : 0.0, gmax, groups * KG, (double)groups * (14 + 6 * KG), 100.0 * need / ((double)groups * L));
    fprintf(stderr, "largest value at the beginning of a group: %d bits, so lanes of at least %d bits\n", maxbits, maxbits + KG + 1);
    fprintf(stderr, "runs per class chosen per level-one node:"); for (int r = 1; r < 64; r++) if (rd[r]) fprintf(stderr, " R=%d: %d", r, rd[r]); fprintf(stderr, "\n");
    return 0;
}
