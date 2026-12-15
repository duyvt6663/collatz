#ifndef NL
#define NL 4
#endif
// Independent referee implementation (review-m-cycle-137), generic number of rises r.
// Same 2-adic description as rises_gmp.c, with exact arithmetic mod 2^256 (N <= 190).
//   nu = -1 + sum_{i<r} ( 2^{E_{i-1}} u_{a_i} - 2^{E_i} u_{a_i} ),  u_a = 2^a 3^{-a}.
// Every odd n < 2^N whose first r runs sum to S >= N + t0 is found as a candidate.
// Mode "max": report the largest S among candidates.  Mode "cycle" (t0 = 1): for every
// candidate with S > N follow T literally until the value drops below 2^71 (then it is
// not on a nontrivial cycle, by Barina's verification); report failures.
// Usage: rises256 r N t0 mode nparts part [startsfile]
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t w[NL]; } u256;
static u256 mk(uint64_t v) { u256 c; memset(&c, 0, sizeof c); c.w[0] = v; return c; }
static int R, N, T0, CYC, NP, PART;
static u256 U[64*NL];
static long long best = 0, ncand = 0, nbig = 0, ndesc = 0, maxsteps = 0;
static mpz_t sn, pw, lim, bestn;
static FILE *out = NULL;
static u256 add(u256 a, u256 b) { u256 c; unsigned __int128 t = 0;
  for (int i = 0; i < NL; i++) { t += (unsigned __int128)a.w[i] + b.w[i]; c.w[i] = (uint64_t)t; t >>= 64; } return c; }
static u256 neg(u256 a) { u256 c; for (int i = 0; i < NL; i++) c.w[i] = ~a.w[i]; u256 one = mk(1); return add(c, one); }
static u256 sub(u256 a, u256 b) { return add(a, neg(b)); }
static u256 shl(u256 a, int s) { u256 c = mk(0); int q = s / 64, r = s % 64;
  for (int i = NL - 1; i >= q; i--) { uint64_t v = a.w[i - q] << r; if (r && i - q - 1 >= 0) v |= a.w[i - q - 1] >> (64 - r); c.w[i] = v; } return c; }
static uint64_t word(const u256 *a, int p) { int q = p / 64, r = p % 64; uint64_t lo = q < NL ? a->w[q] : 0, hi = q + 1 < NL ? a->w[q + 1] : 0;
  return r ? (lo >> r) | (hi << (64 - r)) : lo; }
static u256 mul(u256 a, u256 b) { u256 c = mk(0);
  for (int i = 0; i < NL; i++) { unsigned __int128 carry = 0; for (int j = 0; i + j < NL; j++) {
      unsigned __int128 t = (unsigned __int128)a.w[i] * b.w[j] + c.w[i + j] + carry; c.w[i + j] = (uint64_t)t; carry = t >> 64; } } return c; }
static inline uint64_t maskT(int T) { return T >= 64 ? ~(uint64_t)0 : (((uint64_t)1 << T) - 1); }

static int fastS(u256 n, long *S) {   // first R runs with u256; returns 0 on overflow risk
  *S = 0; u256 one = mk(1);
  for (int i = 0; i < R; i++) {
    u256 m = add(n, one); int k = 0;
    while (!(m.w[0] & 1)) { // shift right by 1
      for (int q = 0; q < NL; q++) m.w[q] = (m.w[q] >> 1) | (q < NL - 1 ? m.w[q + 1] << 63 : 0); k++; }
    *S += k;
    if (i == R - 1) return 1;
    for (int t = 0; t < k; t++) { if (m.w[NL - 1] >> 60) return 0; m = add(add(m, m), m); }
    n = sub(m, one);
    { uint64_t o = 0; for (int q = 0; q < NL; q++) o |= n.w[q]; if (!o) return 0; }
    while (!(n.w[0] & 1)) { for (int q = 0; q < NL; q++) n.w[q] = (n.w[q] >> 1) | (q < NL - 1 ? n.w[q + 1] << 63 : 0); }
  }
  return 1;
}
static void candidate(u256 x) {
  {
    u256 y = x; // reduce mod 2^N
    for (int q = 0; q < NL; q++) { int lo = q * 64; if (lo >= N) y.w[q] = 0; else if (lo + 64 > N) y.w[q] &= ((uint64_t)1 << (N - lo)) - 1; }
    long S;
    if (fastS(y, &S) && S < N + T0) { ncand++; if (S > best) { best = S; } return; }
  }
  // start = x mod 2^N
  mpz_set_ui(sn, 0);
  for (int i = NL - 1; i >= 0; i--) { mpz_mul_2exp(sn, sn, 64); mpz_add_ui(sn, sn, x.w[i]); }
  mpz_fdiv_r_2exp(sn, sn, N);
  if (mpz_even_p(sn)) { fprintf(stderr, "even candidate\n"); exit(2); }
  mpz_t n; mpz_init_set(n, sn);
  long S = 0;
  for (int i = 0; i < R; i++) {               // literal iteration of T over the first R runs
    while (mpz_odd_p(n)) { S++; mpz_mul_ui(n, n, 3); mpz_add_ui(n, n, 1); mpz_tdiv_q_2exp(n, n, 1); }
    if (i == R - 1) break;
    mpz_tdiv_q_2exp(n, n, mpz_scan1(n, 0));
  }
  ncand++;
  if (S > best) { best = S; mpz_set(bestn, sn); }
  if (CYC && S > N) {
    nbig++;
    mpz_set(n, sn); long steps = 0;
    while (mpz_cmp(n, lim) >= 0) {             // literal T until below 2^71
      if (mpz_odd_p(n)) { mpz_mul_ui(n, n, 3); mpz_add_ui(n, n, 1); }
      mpz_tdiv_q_2exp(n, n, 1);
      if (++steps > 10000000) { gmp_printf("DESCENT FAILURE %Zx\n", sn); exit(3); }
    }
    ndesc++; if (steps > maxsteps) maxsteps = steps;
    if (out) { mpz_out_str(out, 16, sn); fputc('\n', out); }
  }
  mpz_clear(n);
}

static void level(int i, u256 s, int D, int aprev, long long *ctr) {
  for (int a = aprev + 1;; a++) {
    if (D + a >= N) { candidate(s); break; }
    u256 Y = add(s, shl(U[a], D));
    uint64_t wy = word(&Y, N);
    for (int d = 1;; d++) {
      int E = D + d;
      if (E + a >= N) {
        if (i == R - 1) {               // final fall reaches bit N: test all longer falls by windows
          uint64_t ca = word(&U[a], a); int z = wy ? __builtin_ctzll(wy) : 64; int hit = (z == 64);
          for (int j = 0; j <= z && j < 64 && !hit; j++) {
            int T = T0 + (N - a + j); if (T > 64) T = 64;
            if (((wy - (ca << j)) & maskT(T)) == 0) hit = 1;
          }
          if (hit) candidate(Y);
        } else candidate(Y);
        break;
      }
      if (i == 1 && NP > 1) { if (((*ctr)++ % NP) != PART) continue; }   // split work by (a1,d1)
      if (i == R - 1) {
        int T = T0 + E; if (T > 64) T = 64;
        if (((wy - word(&U[a], N - E)) & maskT(T)) <= 1) {
          u256 nu = sub(Y, shl(U[a], E));
          uint64_t w = word(&nu, N) & maskT(T);
          if (w == 0) candidate(nu);
        }
      } else level(i + 1, sub(Y, shl(U[a], E)), E, a, ctr);
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 7) return 1;
  R = atoi(argv[1]); N = atoi(argv[2]); T0 = atoi(argv[3]); CYC = !strcmp(argv[4], "cycle");
  NP = atoi(argv[5]); PART = atoi(argv[6]);
  if (argc > 7) out = fopen(argv[7], "w");
  if (N + 66 > 64 * NL || R < 2) return 1;
  mpz_inits(sn, pw, lim, bestn, NULL); mpz_setbit(lim, 71);
  // inverse of 3 mod 2^256 by Newton iteration
  u256 three = mk(3), inv = mk(1), two = mk(2);
  for (int k = 0; k < 10; k++) inv = mul(inv, sub(two, mul(three, inv)));
  u256 chk = mul(inv, three); int bad = chk.w[0] != 1; for (int q = 1; q < NL; q++) bad |= chk.w[q] != 0; if (bad) { fprintf(stderr, "inverse\n"); return 2; }
  u256 c = mk(1);
  for (int a = 1; a < 64*NL; a++) { c = mul(c, inv); U[a] = a < 64*NL ? shl(c, a) : mk(0); }
  u256 m1; memset(&m1, 0xff, sizeof m1);   // -1
  long long ctr = 0;
  // part 0 also handles the candidates that are not split (harmless duplicates elsewhere)
  level(1, m1, 0, 0, &ctr);
  gmp_printf("%d %d max %lld candidates %lld above_N %lld descended %lld maxsteps %lld beststart %Zx\n", R, N, best, ncand, nbig, ndesc, maxsteps, bestn);
  if (out) fclose(out);
  return 0;
}
