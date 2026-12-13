// NOT RUN: this sandbox has no C compiler (cc/gcc/clang/tcc were all absent).
// All reported numbers come from collatz_stats.js.  This file is kept only as
// an unexecuted alternative implementation and must not be cited as evidence.
// Exact statistics of ordinary Collatz total stopping times for all n in [2, N].
// Build: cc -O3 -march=native -o collatz_stats collatz_stats.c -lm
// Run:   ./collatz_stats 100000000
//
// Definition: total stopping time = number of ordinary steps (n -> n/2 if even,
// n -> 3n+1 if odd) until the orbit first reaches 1.  steps(1)=0, so 27 -> 111.
// The dynamic program stores tau[n] for n <= N only.  For an odd n it walks
// forward until the orbit first drops below n; that value is already known
// because n is processed in increasing order.  All orbit arithmetic is 128-bit
// with an explicit capacity guard.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <inttypes.h>
#include <time.h>
#include <string.h>

typedef unsigned __int128 u128;
#define DECADES 10
#define C_OFFSET 10.428L
#define C_CLOCK  10.46L

typedef struct {
    uint64_t count;
    uint64_t within;
    long double sum_steps;      // exact integer sum in a long double
    long double sum_ratio;      // sum steps/ln n
    long double sum_ratio2;     // sum (steps/ln n)^2
    long double sum_z;          // sum (steps-10.428 ln n)/sqrt(ln n)
    long double sum_z2;
    uint64_t odd_count;
    uint64_t odd_within;
    long double odd_sum_steps;
    long double odd_sum_ratio;
    long double odd_sum_ratio2;
    long double odd_sum_z;
    long double odd_sum_z2;
    uint64_t max_steps;
    uint64_t argmax;
} acc_t;

static acc_t acc[DECADES]; // index d = floor(log10(n)); n=2..9 -> d=0

static uint64_t pow10u(int d) {
    uint64_t x = 1;
    while (d-- > 0) x *= 10;
    return x;
}

static void add(acc_t *a, uint64_t n, uint64_t steps) {
    long double L = logl((long double)n);
    long double ratio = (long double)steps / L;
    long double z = ((long double)steps - C_OFFSET * L) / sqrtl(L);
    uint64_t within = ((long double)steps <= floorl(C_CLOCK * L)) ? 1 : 0;

    a->count++;
    a->within += within;
    a->sum_steps += (long double)steps;
    a->sum_ratio += ratio;
    a->sum_ratio2 += ratio * ratio;
    a->sum_z += z;
    a->sum_z2 += z * z;
    if (n & 1) {
        a->odd_count++;
        a->odd_within += within;
        a->odd_sum_steps += (long double)steps;
        a->odd_sum_ratio += ratio;
        a->odd_sum_ratio2 += ratio * ratio;
        a->odd_sum_z += z;
        a->odd_sum_z2 += z * z;
    }
    if (steps > a->max_steps) { a->max_steps = steps; a->argmax = n; }
}

static void combine(acc_t *dst, const acc_t *src) {
    dst->count += src->count;
    dst->within += src->within;
    dst->sum_steps += src->sum_steps;
    dst->sum_ratio += src->sum_ratio;
    dst->sum_ratio2 += src->sum_ratio2;
    dst->sum_z += src->sum_z;
    dst->sum_z2 += src->sum_z2;
    dst->odd_count += src->odd_count;
    dst->odd_within += src->odd_within;
    dst->odd_sum_steps += src->odd_sum_steps;
    dst->odd_sum_ratio += src->odd_sum_ratio;
    dst->odd_sum_ratio2 += src->odd_sum_ratio2;
    dst->odd_sum_z += src->odd_sum_z;
    dst->odd_sum_z2 += src->odd_sum_z2;
    if (src->max_steps > dst->max_steps) { dst->max_steps = src->max_steps; dst->argmax = src->argmax; }
}

static long double mean_ld(long double s, uint64_t n) { return s / (long double)n; }
static long double popsd_ld(long double s, long double s2, uint64_t n) {
    long double m = s / (long double)n;
    long double v = s2 / (long double)n - m*m;
    if (v < 0 && v > -1e-18L) v = 0;
    return sqrtl(v);
}

static void print_header(FILE *f) {
    fprintf(f, "decade,lo,hi,count,mean_steps_over_ln,sd_steps_over_ln,mean_z,sd_z,within_1046ln,share_1046ln,odd_count,odd_mean_steps_over_ln,odd_sd_steps_over_ln,odd_mean_z,odd_sd_z,odd_within_1046ln,odd_share_1046ln,max_steps,argmax_n\n");
}
static void print_row(FILE *f, const char *label, uint64_t lo, uint64_t hi, const acc_t *a) {
    long double mr = mean_ld(a->sum_ratio, a->count);
    long double sr = popsd_ld(a->sum_ratio, a->sum_ratio2, a->count);
    long double mz = mean_ld(a->sum_z, a->count);
    long double sz = popsd_ld(a->sum_z, a->sum_z2, a->count);
    long double omr = a->odd_count ? mean_ld(a->odd_sum_ratio, a->odd_count) : NAN;
    long double osr = a->odd_count ? popsd_ld(a->odd_sum_ratio, a->odd_sum_ratio2, a->odd_count) : NAN;
    long double omz = a->odd_count ? mean_ld(a->odd_sum_z, a->odd_count) : NAN;
    long double osz = a->odd_count ? popsd_ld(a->odd_sum_z, a->odd_sum_z2, a->odd_count) : NAN;
    fprintf(f, "%s,%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%.15Lf,%.15Lf,%.15Lf,%.15Lf,"
               "%" PRIu64 ",%.15Lf,"
               "%" PRIu64 ",%.15Lf,%.15Lf,%.15Lf,%.15Lf,%" PRIu64 ",%.15Lf,"
               "%" PRIu64 ",%" PRIu64 "\n",
            label, lo, hi, a->count, mr, sr, mz, sz,
            a->within, (long double)a->within / (long double)a->count,
            a->odd_count, omr, osr, omz, osz, a->odd_within,
            a->odd_count ? (long double)a->odd_within / (long double)a->odd_count : NAN,
            a->max_steps, a->argmax);
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s N\n", argv[0]); return 2; }
    uint64_t N = strtoull(argv[1], 0, 10);
    if (N < 2) { fprintf(stderr, "N must be >= 2\n"); return 2; }

    struct timespec t0, t1, t2;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint16_t *tau = (uint16_t *)calloc((size_t)N + 1, sizeof(uint16_t));
    if (!tau) { fprintf(stderr, "allocation failed for N=%" PRIu64 "\n", N); return 3; }
    tau[1] = 0;
    const u128 CAP = ((u128)1) << 126;
    uint64_t max_loop = 0, argmax_loop = 0;
    for (uint64_t n = 2; n <= N; n++) {
        uint64_t s;
        if ((n & 1) == 0) {
            s = 1 + tau[n >> 1];
        } else {
            u128 x = n;
            uint64_t t = 0;
            while (x >= (u128)n) {
                if (x & 1) {
                    x = 3 * x + 1;
                    if (x > CAP) { fprintf(stderr, "128-bit capacity guard hit at n=%" PRIu64 "\n", n); return 4; }
                    t++;
                } else {
                    x >>= 1;
                    t++;
                }
                if (t > 1000000) { fprintf(stderr, "runaway pre-descent at n=%" PRIu64 "\n", n); return 4; }
            }
            s = t + tau[(uint64_t)x];
            if (t > max_loop) { max_loop = t; argmax_loop = n; }
        }
        if (s >= 65535) { fprintf(stderr, "tau overflow at n=%" PRIu64 ": %" PRIu64 "\n", n, s); return 4; }
        tau[n] = (uint16_t)s;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    fprintf(stderr, "built tau[2..%" PRIu64 "]; max pre-descent steps=%" PRIu64 " at n=%" PRIu64 "\n",
            N, max_loop, argmax_loop);

    if (N >= 8400511 && (tau[27] != 111 || tau[8400511] != 685)) {
        fprintf(stderr, "validation FAIL: tau[27]=%u tau[8400511]=%u\n", tau[27], tau[8400511]); return 5;
    }

    // Stats pass.  Bin by decimal decade, with the final bin capped at N.
    uint64_t bound = 10;
    int d = 0;
    for (uint64_t n = 2; n <= N; n++) {
        while (n >= bound && d < DECADES - 1) { d++; bound *= 10; }
        add(&acc[d], n, tau[n]);
    }
    clock_gettime(CLOCK_MONOTONIC, &t2);

    acc_t total; memset(&total, 0, sizeof total);
    for (int i = 0; i < DECADES; i++) combine(&total, &acc[i]);

    char path[512];
    snprintf(path, sizeof path, "experiments/pilot-records-4/out/by_decade_N%" PRIu64 ".csv", N);
    FILE *f = fopen(path, "w");
    if (!f) { perror("fopen by_decade"); return 6; }
    print_header(f);
    for (int i = 0; i < DECADES; i++) {
        if (acc[i].count == 0) continue;
        uint64_t lo = (i == 0) ? 2 : pow10u(i);
        uint64_t hi = (i == DECADES - 1) ? N : (pow10u(i + 1) - 1);
        if (hi > N) hi = N;
        char lab[64]; snprintf(lab, sizeof lab, "1e%d", i);
        print_row(f, lab, lo, hi, &acc[i]);
    }
    fclose(f);

    snprintf(path, sizeof path, "experiments/pilot-records-4/out/overall_N%" PRIu64 ".csv", N);
    f = fopen(path, "w");
    if (!f) { perror("fopen overall"); return 6; }
    print_header(f);
    print_row(f, "overall", 2, N, &total);
    fclose(f);

    double build_s = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    double stats_s = (double)(t2.tv_sec - t1.tv_sec) + 1e-9 * (t2.tv_nsec - t1.tv_nsec);
    long double mr = mean_ld(total.sum_ratio, total.count);
    long double sr = popsd_ld(total.sum_ratio, total.sum_ratio2, total.count);
    long double mz = mean_ld(total.sum_z, total.count);
    long double sz = popsd_ld(total.sum_z, total.sum_z2, total.count);
    printf("N=%" PRIu64 " count=%" PRIu64 " odd_count=%" PRIu64 "\n", N, total.count, total.odd_count);
    printf("mean_steps=%.15Lf mean_steps_over_ln=%.15Lf sd_steps_over_ln=%.15Lf\n",
           total.sum_steps / (long double)total.count, mr, sr);
    printf("mean_z=%.15Lf sd_z=%.15Lf\n", mz, sz);
    printf("within_1046ln=%" PRIu64 " share_1046ln=%.15Lf\n",
           total.within, (long double)total.within / (long double)total.count);
    printf("odd_within_1046ln=%" PRIu64 " odd_share_1046ln=%.15Lf\n",
           total.odd_within, (long double)total.odd_within / (long double)total.odd_count);
    printf("max_steps=%" PRIu64 " argmax_n=%" PRIu64 "\n", total.max_steps, total.argmax);
    printf("timing build_tau_s=%.6f stats_s=%.6f total_s=%.6f\n", build_s, stats_s, build_s + stats_s);
    return 0;
}
