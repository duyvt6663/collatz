/* seg.c -- an independent search for the mean reciprocal of the odd members of an orbit of the
   shortcut map T(x) = x/2 (x even), (3x+1)/2 (x odd) that never goes below X0.

   Claim proved when the search ends with no failure:
     for every odd n whose iterates T^i(n), i >= 0, are all >= X0, some initial stretch of the
     orbit (a "segment": the iterates 0 .. j-1, j >= 1) has
         sum over the odd iterates x among them of 1/x  <=  (number of those odd iterates) / Y.
   Cutting a cycle into such segments, one after the other, gives  sum_{odd x in cycle} 1/x <= K / Y.

   Tree: a node at depth j is a parity pattern of the first j iterates, equivalently a residue
   class r mod 2^j of the start n. For n in the class, iterate i is (3^{o_i} n + c_i) / 2^i >= n / rho_i,
   rho_i = 2^i / 3^{o_i}, and c_i / 3^{o_i} = A_i / 3 with A_i = sum over odd positions p < i of rho_p.
   So:  n >= X0 * rho_i - A_i / 3 for every i <= j   (all iterates >= X0),
        sum of reciprocals of the odd iterates among 0..j-1  <=  A_j / n.
   A node is closed when the least n of the class allowed by the first line makes A_j / n <= cnt / Y.
   Floating point is used with margins that only make the test harder to pass.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef unsigned __int128 u128;
typedef unsigned long long u64;

static u128 X0, Y;
static double X0d, Yd;
static int realmode = 0;
static int CLASSMAX = 100;
static long SINGLEMAX = 500000;
static int splitdepth = 0;
static u64 widx = 0, W = 1, splitcount = 0;
static long long only_index = -1;
static u64 nodes = 0, leaves = 0, singles = 0, fails = 0, single_steps = 0, leaves_inadm = 0;
static int maxdepth_class = 0;
static long maxdepth_single = 0;
static const double M1 = 1e-9;
static const u128 BIG = ((u128)1) << 124;

static void die(const char *m) { fprintf(stderr, "ABORT: %s\n", m); exit(3); }

/* lower bound (an integer not above the true one) for an admissible n */
static inline u128 lower_bound(double A, double rhomax) {
    double lbd = X0d * rhomax * (1.0 - M1) - A / 3.0 - 2.0;
    if (lbd <= 0) return 0;
    if (lbd >= 1.0e37) die("lower bound too large");
    return (u128)lbd;
}
/* integer not below A*Y/cnt */
static inline u128 need(double A, int cnt) {
    double B = A * Yd / (double)cnt * (1.0 + M1) + 2.0;
    if (B >= 1.0e37) die("needed bound too large");
    return (u128)B + 1;
}
/* is the class r mod 2^j closed?  (j < 127) */
static inline int closed(int j, u128 r, int cnt, double A, double rhomax) {
    if (cnt == 0) return 0;
    u128 LB = lower_bound(A, rhomax), nstar;
    if (realmode) nstar = LB;
    else if (r >= LB) nstar = r;
    else {
        u128 d = LB - r;
        u128 k = (d + (((u128)1) << j) - 1) >> j;
        nstar = r + (k << j);
    }
    return nstar >= need(A, cnt);
}

/* follow the one number r after depth CLASSMAX; every other member of its class is >= 2^CLASSMAX */
static void single(int j0, u128 r, u128 v, int cnt, double A, double rho, double rhomax) {
    long j = j0;
    u128 floor_other = ((u128)1) << CLASSMAX;
    singles++;
    for (;;) {
        /* the node containing r at depth j */
        u128 LB = lower_bound(A, rhomax);
        u128 nd = need(A, cnt);
        if (nd > floor_other) { fails++; fprintf(stderr, "FAIL: other members of a deep class not covered\n"); return; }
        if (r < LB) { leaves++; leaves_inadm++; break; }      /* r itself falls below X0: only larger members remain */
        if (r >= nd) { leaves++; break; }
        if (j - j0 >= SINGLEMAX) { fails++; fprintf(stderr, "FAIL: one number stays open too long\n"); return; }
        /* the sibling child (the class without r) must close: its members are >= 2^CLASSMAX */
        {
            double A2, rho2; int cnt2;
            if (v & 1) { A2 = A; cnt2 = cnt; rho2 = rho * 2.0; }                 /* r goes odd, sibling goes even */
            else       { A2 = A + rho; cnt2 = cnt + 1; rho2 = rho * 2.0 / 3.0; } /* r goes even, sibling goes odd */
            double rm2 = rhomax > rho2 ? rhomax : rho2;
            (void)rm2;
            if (cnt2 == 0 || need(A2, cnt2) > floor_other) { fails++; fprintf(stderr, "FAIL: sibling of a deep class not covered\n"); return; }
            nodes++; leaves++;
        }
        /* step r */
        if (v & 1) {
            if (v >= BIG) die("value overflow in single mode");
            A += rho; cnt++; v = (3 * v + 1) >> 1; rho = rho * 2.0 / 3.0;
        } else { v >>= 1; rho = rho * 2.0; }
        if (rho > rhomax) rhomax = rho;
        j++; nodes++; single_steps++;
    }
    if (j > maxdepth_single) maxdepth_single = j;
}

static void dfs(int j, u128 r, u128 v, u128 pow3, int cnt, double A, double rho, double rhomax) {
    int mine = 1;
    if (W > 1) {
        if (j == splitdepth) { if (only_index >= 0) { if ((long long)(splitcount++) != only_index) return; } else { u64 h = (splitcount++) * 0x9E3779B97F4A7C15ULL; if (((h >> 32) % W) != widx) return; } }
        else if (j < splitdepth && only_index >= 0) mine = 0;
        else if (j < splitdepth && only_index < 0) mine = (widx == 0);
    }
    if (mine) { nodes++; if ((nodes & ((1ULL << 34) - 1)) == 0) { fprintf(stderr, "progress w=%llu nodes %llu depth %d\n", widx, nodes, j); fflush(stderr); } }
    if (closed(j, r, cnt, A, rhomax)) { if (mine) leaves++; return; }
    if (j > maxdepth_class) maxdepth_class = j;
    if (!realmode && j >= CLASSMAX) { single(j, r, v, cnt, A, rho, rhomax); return; }
    if (realmode && j >= CLASSMAX) { fails++; return; }
    if (j == 0) {
        /* the start is odd: only the odd child */
        dfs(1, 1, 2, 3, 1, 1.0, 2.0 / 3.0, 1.0);
        return;
    }
    if (v >= BIG || pow3 >= BIG) die("value overflow in class mode");
    /* odd child: iterate j is odd */
    {
        u128 r1 = r, v1 = v;
        if (!realmode && (v & 1) == 0) { r1 = r + (((u128)1) << j); v1 = v + pow3; }
        double nr = rho * 2.0 / 3.0;
        u128 nv = realmode ? 0 : ((3 * v1 + 1) >> 1);
        dfs(j + 1, r1, nv, realmode ? 1 : pow3 * 3, cnt + 1, A + rho, nr, rhomax > nr ? rhomax : nr);
    }
    /* even child: iterate j is even */
    {
        u128 r1 = r, v1 = v;
        if (!realmode && (v & 1)) { r1 = r + (((u128)1) << j); v1 = v + pow3; }
        double nr = rho * 2.0;
        dfs(j + 1, r1, realmode ? 0 : (v1 >> 1), pow3, cnt, A, nr, rhomax > nr ? rhomax : nr);
    }
}

static u128 parse_u128(const char *s) { u128 x = 0; for (; *s; s++) { if (*s < '0' || *s > '9') die("bad number"); x = x * 10 + (u128)(*s - '0'); } return x; }

int main(int argc, char **argv) {
    /* usage: seg a s b [classmax] [splitdepth workers index] [real]
       X0 = a * 2^s,  Y = b * 2^s */
    if (argc < 4) { fprintf(stderr, "usage: seg a s b [classmax [splitdepth workers index [real]]]\n"); return 2; }
    u128 a = parse_u128(argv[1]); int s = atoi(argv[2]); u128 b = parse_u128(argv[3]);
    if (argc > 4) CLASSMAX = atoi(argv[4]);
    if (argc > 7) { splitdepth = atoi(argv[5]); W = strtoull(argv[6], 0, 10); widx = strtoull(argv[7], 0, 10); }
    if (argc > 8 && strcmp(argv[8], "real") == 0) realmode = 1;
    if (argc > 9) only_index = atoll(argv[9]);
    if (CLASSMAX > 110 && !realmode) die("classmax above 110");
    X0 = a << s; Y = b << s;
    X0d = (double)X0; Yd = (double)Y;
    dfs(0, 0, 0, 1, 0, 0.0, 1.0, 1.0);
    printf("a=%llu s=%d b=%llu classmax=%d real=%d split=%d (reached by %llu) W=%llu w=%llu | nodes %llu leaves %llu (of them start below X0: %llu) | max class depth %d | followed singly %llu, steps %llu, max depth %ld | failures %llu\n",
           (u64)a, s, (u64)b, CLASSMAX, realmode, splitdepth, splitcount, W, widx, nodes, leaves, leaves_inadm, maxdepth_class, singles, single_steps, maxdepth_single, fails);
    return fails ? 1 : 0;
}
