// Independent W33/W34 probe. Shortcut map T(x)=x/2 (even), (a*x+c)/2 (odd).
// Usage: probe RULE K LO THREADS DOV FULLBAND [PROBE_X ...]
//   RULE: p1 (3x+1), m1 (3x-1), p5 (5x+1); LO: 0 -> starts 1<=x<2^K, 1 -> 2^(K-1)<=x<2^K
//   DOV: 1 -> W34 V computation; FULLBAND: 1 -> also replay every y in (B,2B) (3x+1/3x-1: y%3!=0)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <time.h>
#include <sys/resource.h>

typedef unsigned __int128 u128;
static int RA = 3, RC = 1;          // odd branch (RA*x+RC)/2, RC in {+1,-1}
static int K; static u128 B;
static int NT;
static const u128 LIMIT = ((u128)1) << 124;   // stop tracing (unresolved) above this
#define CAPW33 10000000L   // step cap for the W33 runs (values are confined to (B,H])
#define CAPV  100000000L   // step cap for the W34 stopped paths

static inline u128 T(u128 x) {
  if (x & 1) return RC > 0 ? (RA * x + 1) >> 1 : (RA * x - 1) >> 1;
  return x >> 1;
}
static void pr128(FILE *f, u128 v) {
  char b[50]; int i = 49; b[i] = 0;
  if (v == 0) { fputc('0', f); return; }
  while (v) { b[--i] = '0' + (int)(v % 10); v /= 10; }
  fputs(b + i, f);
}
static int cmp128(const void *a, const void *b) {
  u128 x = *(const u128 *)a, y = *(const u128 *)b; return x < y ? -1 : x > y;
}
static size_t uniq(u128 *a, size_t n) {
  if (!n) return 0; qsort(a, n, sizeof(u128), cmp128);
  size_t m = 1; for (size_t i = 1; i < n; i++) if (a[i] != a[m - 1]) a[m++] = a[i];
  return m;
}
typedef struct { u128 *a; size_t n, cap; } vec;
typedef struct { uint64_t *a; size_t n, cap; } vec64;
static int cmp64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
static size_t uniq64(uint64_t *a, size_t n) {
  if (!n) return 0; qsort(a, n, sizeof(uint64_t), cmp64);
  size_t m = 1; for (size_t i = 1; i < n; i++) if (a[i] != a[m - 1]) a[m++] = a[i];
  return m;
}
static void push64(vec64 *v, uint64_t x) {
  if (v->n == v->cap) { v->cap = v->cap ? v->cap + v->cap / 2 : 1024; v->a = realloc(v->a, v->cap * sizeof(uint64_t)); if (!v->a) { fprintf(stderr, "oom\n"); exit(2); } }
  v->a[v->n++] = x;
}
static void push(vec *v, u128 x) {
  if (v->n == v->cap) { v->cap = v->cap ? v->cap * 2 : 1024; v->a = realloc(v->a, v->cap * sizeof(u128)); if (!v->a) { fprintf(stderr, "oom\n"); exit(2); } }
  v->a[v->n++] = x;
}
static double now() { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }

// ---------------- phase 1: kept starts (+ W34 tracing) ----------------
static u128 XLO, XHI;   // odd x in [XLO, XHI)
static int DOV;
#define NG 64
typedef struct {
  int id; vec ys; vec pos; vec64 pos64;            // first-band y; positive-gain integers u
  uint64_t kept, occ, unres, maxlen; long double occsum, m1sum;
  u128 m1sum_exact, occsum_exact;
  long double grp[NG];               // window-min group sums (windows inside the stopped path)
  long double bestVx; u128 bestx; u128 maxval; u128 maxval_x;
  u128 *path; size_t pcap;
  int *dq; size_t dqcap;
} p1arg;

static u128 g_of(u128 u) {  // g_k(u) = max(0, min_{1<=j<=K} T^j(u) - u)
  u128 v = u, mn = 0; int first = 1;
  for (int j = 1; j <= K; j++) { v = T(v); if (v <= u) return 0; if (first || v < mn) { mn = v; first = 0; } }
  return mn - u;
}

static void *p1(void *vp) {
  p1arg *a = vp;
  uint64_t span = (uint64_t)((XHI - XLO + 1) / 2);    // number of odd candidates
  uint64_t lo = span * a->id / NT, hi = span * (a->id + 1) / NT;
  for (uint64_t t = lo; t < hi; t++) {
    u128 x = XLO + 2 * (u128)t, v = x, m1 = 0; int ok = 1;
    for (int i = 1; i <= K; i++) { v = T(v); if (v <= B) { ok = 0; break; } if (i == 1 || v < m1) m1 = v; }
    if (!ok) continue;
    a->kept++;
    if (v < 2 * B) push(&a->ys, v);
    if (!DOV) continue;
    // stopped path v_1..v_{tau-1} > B, then K more values for the gains
    size_t L = 0; u128 w = x; int unres = 0; long tau = -1;
    for (long i = 1;; i++) {
      if (w >= LIMIT || i > CAPV) { unres = 1; break; }
      w = T(w);
      if ((size_t)i >= a->pcap) { a->pcap = a->pcap ? a->pcap * 2 : 4096; a->path = realloc(a->path, a->pcap * sizeof(u128)); }
      a->path[i] = w; L = i;
      if (tau < 0 && w <= B) tau = i;
      if (tau >= 0 && i >= tau - 1 + K) break;
    }
    if (unres) { a->unres++; fprintf(stderr, "UNRESOLVED V start x="); pr128(stderr, x); fprintf(stderr, "\n"); continue; }
    u128 *p = a->path;
    if ((uint64_t)tau > a->maxlen) a->maxlen = tau;
    a->m1sum_exact += m1; a->m1sum += (long double)m1;
    long double Vx = (long double)m1;
    for (long i = 1; i < tau; i++) {
      if (p[i] > a->maxval) { a->maxval = p[i]; a->maxval_x = x; }
      u128 u = p[i], mn = 0; int pos = 1;
      for (long j = i + 1; j <= i + K; j++) { if (p[j] <= u) { pos = 0; break; } if (j == i + 1 || p[j] < mn) mn = p[j]; }
      if (pos) { u128 gg = mn - u; a->occ++; a->occsum_exact += gg; a->occsum += (long double)gg; Vx += (long double)gg; if (u >> 64) push(&a->pos, u); else push64(&a->pos64, (uint64_t)u); }
    }
    if (Vx > a->bestVx) { a->bestVx = Vx; a->bestx = x; }
    // sliding-window minima m_i for windows v_i..v_{i+K-1} with i+K-1 <= tau-1
    long nw = tau - K;  // number of complete windows
    if (nw >= 1) {
      if ((size_t)tau + 2 > a->dqcap) { a->dqcap = tau + 4096; a->dq = realloc(a->dq, a->dqcap * sizeof(int)); }
      int *dq = a->dq; long h = 0, e = 0;
      for (long j = 1; j <= tau - 1; j++) {
        while (e > h && p[dq[e - 1]] >= p[j]) e--;
        dq[e++] = (int)j;
        long i = j - K + 1;
        if (i >= 1) { while (dq[h] < i) h++; long gi = (i - 1) / K; if (gi >= NG) gi = NG - 1; a->grp[gi] += (long double)p[dq[h]]; }
      }
    }
  }
  a->pos64.n = uniq64(a->pos64.a, a->pos64.n); if (a->pos64.n) a->pos64.a = realloc(a->pos64.a, a->pos64.n * sizeof(uint64_t));
  a->pos.n = uniq(a->pos.a, a->pos.n);
  return 0;
}

// ---------------- W33: run each y until <=B or >H ----------------
static u128 *Y; static size_t NY; static u128 H; static int N;
#define NBIN 2000
typedef struct { int id; size_t lo, hi; uint64_t bins[NBIN + 1], succ, ret, unres, maxt; u128 *atn, *at2n; int fullband; uint64_t fbcount; } w33arg;
static void *w33(void *vp) {
  w33arg *a = vp;
  for (size_t idx = a->lo; idx < a->hi; idx++) {
    u128 y;
    if (a->fullband) { y = B + 1 + (u128)idx; if (RA == 3 && y % 3 == 0) continue; a->fbcount++; }
    else y = Y[idx];
    u128 v = y; long t = 0; int fate = 0;
    for (;;) {
      t++; v = T(v);
      if (v <= B) { fate = 1; break; }
      if (v > H) { fate = 2; break; }
      if (t >= CAPW33) { fate = 3; break; }
      if (!a->fullband) { if (t == N) a->atn[idx] = v; if (t == 2 * N) a->at2n[idx] = v; }
    }
    if ((uint64_t)t > a->maxt) a->maxt = t;
    if (fate == 1) a->ret++;
    else if (fate == 2) { a->succ++; long b = (t - 1) / N; if (b > NBIN) b = NBIN; a->bins[b]++; }
    else { a->unres++; fprintf(stderr, "UNRESOLVED W33 y="); pr128(stderr, y); fprintf(stderr, "\n"); }
  }
  return 0;
}
static void snap(const char *tag, u128 *arr, size_t n, int bits) {
  u128 *v = malloc(n * sizeof(u128)), *r = malloc(n * sizeof(u128)); size_t c = 0;
  u128 mask = (((u128)1) << bits) - 1;
  for (size_t i = 0; i < n; i++) if (arr[i]) { v[c] = arr[i]; r[c] = arr[i] & mask; c++; }
  size_t dv = uniq(v, c), dr = uniq(r, c);
  printf("  %s survivors=%zu distinct_values=%zu distinct_residues_mod_2^%d=%zu\n", tag, c, dv, bits, dr);
  free(v); free(r);
}

static void run_w33(int h, int fullband) {
  H = B << h;
  w33arg *args = calloc(NT, sizeof(w33arg)); pthread_t *th = malloc(NT * sizeof(pthread_t));
  u128 *atn = NULL, *at2n = NULL; size_t total = fullband ? (size_t)(B - 1) : NY;
  if (!fullband) { atn = calloc(NY ? NY : 1, sizeof(u128)); at2n = calloc(NY ? NY : 1, sizeof(u128)); }
  for (int i = 0; i < NT; i++) { args[i].id = i; args[i].lo = total * i / NT; args[i].hi = total * (i + 1) / NT; args[i].atn = atn; args[i].at2n = at2n; args[i].fullband = fullband; pthread_create(&th[i], 0, w33, &args[i]); }
  uint64_t bins[NBIN + 1] = {0}, succ = 0, ret = 0, unres = 0, maxt = 0, fb = 0;
  for (int i = 0; i < NT; i++) { pthread_join(th[i], 0); succ += args[i].succ; ret += args[i].ret; unres += args[i].unres; fb += args[i].fbcount; if (args[i].maxt > maxt) maxt = args[i].maxt; for (int b = 0; b <= NBIN; b++) bins[b] += args[i].bins[b]; }
  int last = -1; for (int b = 0; b <= NBIN; b++) if (bins[b]) last = b;
  printf("%s h=%d H=2^%d n=%d starts=%llu successes=%llu returns=%llu unresolved=%llu max_steps=%llu\n", fullband ? "FULLBAND" : "W33", h, K + h, N,
         (unsigned long long)(fullband ? fb : NY), (unsigned long long)succ, (unsigned long long)ret, (unsigned long long)unres, (unsigned long long)maxt);
  printf("  bins(width n):"); for (int b = 0; b <= (last < 3 ? 3 : last); b++) printf(" %llu", (unsigned long long)bins[b]); printf("\n");
  if (!fullband) { snap("t=n ", atn, NY, N); snap("t=2n", at2n, NY, N); free(atn); free(at2n); }
  free(args); free(th);
}

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage\n"); return 1; }
  if (!strcmp(argv[1], "p1")) { RA = 3; RC = 1; } else if (!strcmp(argv[1], "m1")) { RA = 3; RC = -1; } else if (!strcmp(argv[1], "p5")) { RA = 5; RC = 1; } else return 1;
  K = atoi(argv[2]); int LO = atoi(argv[3]); NT = atoi(argv[4]); DOV = atoi(argv[5]); int FB = atoi(argv[6]);
  B = ((u128)1) << K; N = K - 7; if (N < 1) N = 1;
  XLO = LO ? (((u128)1) << (K - 1)) + 1 : 1; XHI = B;   // odd x only (even x has T(x)=x/2<B)
  double t0 = now();
  p1arg *args = calloc(NT, sizeof(p1arg)); pthread_t *th = malloc(NT * sizeof(pthread_t));
  for (int i = 0; i < NT; i++) { args[i].id = i; pthread_create(&th[i], 0, p1, &args[i]); }
  vec ys = {0}; uint64_t kept = 0, occ = 0, unres = 0, maxlen = 0; long double grp[NG] = {0}, bestVx = 0; u128 bestx = 0, m1e = 0, occe = 0, maxval = 0, maxval_x = 0;
  size_t npos = 0; for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  for (int i = 0; i < NT; i++) { npos += args[i].pos.n; }
  u128 *P = malloc((npos ? npos : 1) * sizeof(u128)); size_t q = 0;   // the rare contributors >= 2^64
  for (int i = 0; i < NT; i++) {
    p1arg *a = &args[i]; kept += a->kept; occ += a->occ; unres += a->unres; if (a->maxlen > maxlen) maxlen = a->maxlen;
    m1e += a->m1sum_exact; occe += a->occsum_exact;
    for (int g = 0; g < NG; g++) grp[g] += a->grp[g];
    if (a->bestVx > bestVx) { bestVx = a->bestVx; bestx = a->bestx; }
    if (a->maxval > maxval) { maxval = a->maxval; maxval_x = a->maxval_x; }
    for (size_t j = 0; j < a->ys.n; j++) push(&ys, a->ys.a[j]);
    memcpy(P + q, a->pos.a, a->pos.n * sizeof(u128)); q += a->pos.n; free(a->pos.a);   // pos64 kept for the merge below free(a->ys.a); free(a->path); free(a->dq);
  }
  double t1 = now();
  NY = uniq(ys.a, ys.n); Y = ys.a;
  long double B2 = (long double)B * (long double)B;
  printf("RULE %s K=%d LO=%s kept_starts=%llu first_band_y=%zu distinct_first_band_y=%zu phase1_s=%.2f\n", argv[1], K, LO ? "2^(K-1)" : "1",
         (unsigned long long)kept, ys.n, NY, t1 - t0);
  if (DOV) {
    size_t nu128 = uniq(P, npos), nu = 0;
    u128 Vsum = m1e; long double band_s[130] = {0}; uint64_t band_c[130] = {0}; u128 bigg = 0, bigu = 0;
    size_t *ix = calloc(NT, sizeof(size_t));
    for (size_t i = 0;; i++) {   // NT-way merge of the sorted per-thread 64-bit lists, then the 128-bit list
      u128 u;
      int best = -1; uint64_t bv = 0;
      for (int t = 0; t < NT; t++) if (ix[t] < args[t].pos64.n && (best < 0 || args[t].pos64.a[ix[t]] < bv)) { best = t; bv = args[t].pos64.a[ix[t]]; }
      if (best >= 0) { u = bv; for (int t = 0; t < NT; t++) if (ix[t] < args[t].pos64.n && args[t].pos64.a[ix[t]] == bv) ix[t]++; }
      else { size_t r = i - nu; if (r >= nu128) break; u = P[r]; }
      if (best >= 0) nu++;
      u128 gg = g_of(u); Vsum += gg;
      int j = 0; u128 r = u / B; while (r > 1) { r >>= 1; j++; }
      band_c[j]++; band_s[j] += (long double)gg;
      if (gg > bigg) { bigg = gg; bigu = u; }
    }
    for (int t = 0; t < NT; t++) free(args[t].pos64.a);
    nu += nu128;
    printf("V K=%d sum_m1/B^2=%.6Lf positive_occurrences=%llu distinct_contributors=%zu V=", K, (long double)m1e / B2, (unsigned long long)occ, nu);
    pr128(stdout, Vsum); printf(" V/B^2=%.6Lf every_occurrence_V/B^2=%.6Lf target=B^2/2 %s unresolved=%llu max_stop_time=%llu\n",
         (long double)Vsum / B2, ((long double)m1e + (long double)occe) / B2, (Vsum * 2 <= B * B) ? "HOLDS" : "FAILS", (unsigned long long)unres, (unsigned long long)maxlen);
    printf("  largest single-start V_x/B^2=%.6Lf at x=", bestVx / B2); pr128(stdout, bestx);
    printf("; largest single gain="); pr128(stdout, bigg); printf(" at u="); pr128(stdout, bigu); printf("; highest value on a stopped path="); pr128(stdout, maxval); printf(" from x="); pr128(stdout, maxval_x); printf("\n");
    printf("  bands(j: contributors, sum/B^2):");
    for (int j = 0; j < 130; j++) if (band_c[j]) printf(" %d:%llu,%.6Lf", j, (unsigned long long)band_c[j], band_s[j] / B2);
    printf("\n  window-min group sums/B^2 (groups of K start times):");
    int lastg = 0; for (int g = 0; g < NG; g++) if (grp[g] > 0) lastg = g;
    for (int g = 0; g <= lastg && g < 12; g++) printf(" %.4Lf", grp[g] / B2);
    printf("\n");
  }
  free(P);
  double t2 = now();
  int hs[3] = {5, 6, 16};
  for (int i = 0; i < 3; i++) run_w33(hs[i], 0);
  if (FB) for (int i = 0; i < 3; i++) run_w33(hs[i], 1);
  // probes
  for (int a = 7; a < argc; a++) {
    u128 x = (u128)strtoull(argv[a], 0, 10), v = x; int ok = 1;
    for (int i = 1; i <= K; i++) { v = T(v); if (v <= B) { ok = 0; break; } }
    printf("PROBE x=%s kept=%d y=", argv[a], ok); pr128(stdout, v); printf(" in_first_band=%d\n", ok && v < 2 * B);
    for (int i = 0; i < 3; i++) {
      u128 HH = B << hs[i], w = v; long t = 0; int fate = 0;
      while (ok) { t++; w = T(w); if (w <= B) { fate = 1; break; } if (w > HH) { fate = 2; break; } }
      printf("  h=%d fate=%s at y-time %ld (x-time %ld) value=", hs[i], fate == 2 ? "exceeds_H" : "returns_to_<=B", t, t + K); pr128(stdout, w); printf("\n");
    }
  }
  struct rusage ru; getrusage(RUSAGE_SELF, &ru);
  printf("TIME total_s=%.2f w33_s=%.2f maxrss_MB=%.1f\n", now() - t0, now() - t2, ru.ru_maxrss / 1048576.0);
  return 0;
}
