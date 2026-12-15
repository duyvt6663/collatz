// Independent referee implementation (review-m-cycle-137).
// Computes B_r(N) = max over odd n < 2^N of the sum of the first r odd-run lengths
// of the shortcut map T(n) = (3n+1)/2 (n odd), n/2 (n even), for r = 2, 3.
// Method (from definitions): a parity prefix of length w fixes n mod 2^w.  With cumulative
// odd counts a_1<...<a_{r-1} and falls d_i (E_i = d_1+...+d_i), the 2-adic start whose
// r-th run never ends is  nu = -1 + sum_i ( 2^{E_{i-1}} u_{a_i} - 2^{E_i} u_{a_i} ),
// u_a = 2^a * 3^{-a}.  A start n < 2^N with run sum S >= N + t0 must equal nu mod 2^N and
// bits [N, N+t0+E_{r-1}) of nu must vanish.  We scan every (a_i, d_i) with a 64-bit window
// filter (borrow-tolerant), then simulate every surviving candidate exactly.
// Usage: rises_gmp r N t0 [claimedB]   prints: r N maxS candidates countAboveClaim
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int R, N, T0, P;
static long long CLAIM = -1;
static int NP = 1, PART = 0;
static long long best = 0, ncand = 0, above = 0;
static mpz_t bestn;
static mpz_t *U;          // U[a] = u_a mod 2^P  (only for r==3; r==2 uses rolling)
static mpz_t tmp, tmp2, simn, pw;

static uint64_t word(const mpz_t x, long p) {      // bits p..p+63 of x >= 0
  if (p < 0) { uint64_t w = word(x, 0); return w << (-p); }
  long j = p / 64; int s = p % 64;
  uint64_t lo = mpz_getlimbn(x, j);
  if (!s) return lo;
  uint64_t hi = mpz_getlimbn(x, j + 1);
  return (lo >> s) | (hi << (64 - s));
}

static long simulate(const mpz_t start) {          // sum of first R run lengths
  mpz_set(simn, start);
  long S = 0;
  for (int i = 0; i < R; i++) {
    mpz_add_ui(simn, simn, 1);
    unsigned long k = mpz_scan1(simn, 0);
    S += k;
    if (i == R - 1) break;
    mpz_tdiv_q_2exp(simn, simn, k);
    mpz_ui_pow_ui(pw, 3, k);
    mpz_mul(simn, simn, pw);
    mpz_sub_ui(simn, simn, 1);
    mpz_tdiv_q_2exp(simn, simn, mpz_scan1(simn, 0));
  }
  return S;
}

static void candidate(const mpz_t x) {             // x = nu (mod 2^P); start = x mod 2^N
  mpz_fdiv_r_2exp(tmp2, x, N);
  if (mpz_sgn(tmp2) <= 0 || mpz_even_p(tmp2)) { fprintf(stderr, "bad candidate\n"); exit(2); }
  long S = simulate(tmp2);
  ncand++;
  if (S > best) { best = S; mpz_set(bestn, tmp2); }
  if (CLAIM >= 0 && S > CLAIM) above++;
}

static inline uint64_t maskT(int T) { return T >= 64 ? ~(uint64_t)0 : (((uint64_t)1 << T) - 1); }

// last level: Y = partial sum including +2^D u_a ; scan the final fall d
static void leaf(const mpz_t Y, const mpz_t u, long a, long D) {
  uint64_t wy = word(Y, N);
  for (long d = 1;; d++) {
    long E = D + d;
    if (E + a >= N) { candidate(Y); break; }   // 2^E u_a = 0 mod 2^N: start fixed
    int T = T0 + E; if (T > 64) T = 64;
    uint64_t wv = word(u, N - E);              // window of 2^E u_a at bit N
    if (((wy - wv) & maskT(T)) <= 1) {
      mpz_mul_2exp(tmp, u, E);
      mpz_sub(tmp, Y, tmp);
      mpz_fdiv_r_2exp(tmp, tmp, P);
      mpz_fdiv_r_2exp(tmp2, tmp, N + T);       // exact check of the window
      if (mpz_sizeinbase(tmp2, 2) <= (size_t)N || mpz_sgn(tmp2) == 0) candidate(tmp);
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 4) return 1;
  R = atoi(argv[1]); N = atoi(argv[2]); T0 = atoi(argv[3]);
  if (argc > 4) CLAIM = atoll(argv[4]);
  if (argc > 7) { NP = atoi(argv[6]); PART = atoi(argv[7]); }
  if (R != 2 && R != 3) return 1;
  P = N + 256;
  mpz_inits(bestn, tmp, tmp2, simn, pw, NULL);
  mpz_t s0, c, Y, Z, u, mod;
  mpz_inits(s0, c, Y, Z, u, mod, NULL);
  mpz_set_si(s0, -1); mpz_fdiv_r_2exp(s0, s0, P);    // -1 mod 2^P
  if (R == 2) {
    mpz_set_ui(c, 1);                                // c = 3^{-a} mod 2^P, rolled by exact division
    for (long a = 1;; a++) {
      while (!mpz_divisible_ui_p(c, 3)) { mpz_set_ui(mod, 0); mpz_setbit(mod, P); mpz_add(c, c, mod); }
      mpz_divexact_ui(c, c, 3);
      mpz_fdiv_r_2exp(c, c, P);
      if (a >= N) { if (PART == 0) candidate(s0); break; }          // valuation of +u_a is a
      if (a % NP != PART) continue;          // work split (every part rolls c)
      mpz_mul_2exp(u, c, a); mpz_fdiv_r_2exp(u, u, P);
      mpz_add(Y, s0, u); mpz_fdiv_r_2exp(Y, Y, P);
      leaf(Y, u, a, 0);
    }
  } else {
    U = malloc(sizeof(mpz_t) * (N + 2));
    mpz_set_ui(c, 1);
    for (long a = 1; a <= N; a++) {
      while (!mpz_divisible_ui_p(c, 3)) { mpz_set_ui(mod, 0); mpz_setbit(mod, P); mpz_add(c, c, mod); }
      mpz_divexact_ui(c, c, 3); mpz_fdiv_r_2exp(c, c, P);
      mpz_init(U[a]); mpz_mul_2exp(U[a], c, a); mpz_fdiv_r_2exp(U[a], U[a], P);
    }
    for (long a1 = 1;; a1++) {
      if (a1 >= N) { candidate(s0); break; }
      mpz_add(Y, s0, U[a1]); mpz_fdiv_r_2exp(Y, Y, P);      // -1 + u_a1
      for (long d1 = 1;; d1++) {
        if (d1 + a1 >= N) { candidate(Y); break; }
        mpz_mul_2exp(tmp, U[a1], d1); mpz_sub(Z, Y, tmp); mpz_fdiv_r_2exp(Z, Z, P);
        for (long a2 = a1 + 1;; a2++) {
          if (d1 + a2 >= N) { candidate(Z); break; }
          mpz_mul_2exp(tmp, U[a2], d1); mpz_add(u, Z, tmp); mpz_fdiv_r_2exp(u, u, P); // u := Y2
          leaf(u, U[a2], a2, d1);
        }
      }
    }
  }
  printf("%d %d %lld %lld %lld\n", R, N, best, ncand, above);
  if (argc > 5) { FILE *f = fopen(argv[5], "w"); mpz_out_str(f, 16, bestn); fputc('\n', f); fclose(f); }
  return 0;
}
