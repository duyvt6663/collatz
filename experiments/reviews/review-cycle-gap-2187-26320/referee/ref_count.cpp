// Referee's own counter for the cycle-gap residue certificate, written from DRAFT.md.
// Different organisation from the author's count.cpp: exact forward/backward minima over all
// predecessors, explicit two-moment tables Q0 (count) and Q1 (sum of a') per price prefix,
// and a direct cyclic range sum. Usage: ref_count [first_cell last_cell_exclusive] < table
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <vector>
#include <algorithm>
#include <iostream>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef __int128 i128;
const int MH = 200, NP = 64; const long long INF = 1LL << 50;
int n, T, b, slope, top, S, ncells, pivot, Atot; const int g = 512, KH = 3, ROWS = 10;
int f[NP], maxh[NP]; long long cost[NP][MH], phi[MH], fwdmin[NP][MH], bwdmin[NP][MH];
u64 term[NP][MH], lo, hi;
struct Ent { u64 res; int c; int h; };
std::vector<Ent> Lv[NP], Rv[NP];

void goL(int i, int h, long long l, u64 res) {
  l += cost[i][h] + b;
  if (l - (long long)b * (i + 1) + bwdmin[i][h] >= T) return;
  res += term[i][h];
  if (l >= pivot) { assert(i < n); Lv[i].push_back({res, (int)l, h}); return; }
  int d = f[i + 1] - f[i];
  for (int H = 0; H <= h + d - 1 && H <= maxh[i + 1]; H++) goL(i + 1, H, l, res);
}
void goR(int i, int h, long long r, u64 res) {
  r += cost[i][h] + b;
  if (r >= Atot - pivot) return;
  if (r - (long long)b * (n - i + 1) + fwdmin[i][h] >= T) return;
  if (i < n) res += term[i][h];
  if (i == 0) return;
  if (!Lv[i - 1].empty()) Rv[i - 1].push_back({res, (int)r, h});
  int d = f[i] - f[i - 1];
  for (int hp = std::max(0, h + 1 - d); hp <= maxh[i - 1]; hp++) goR(i - 1, hp, r, res);
}
int mbits;
i128 joinsplit(int i, int H) {
  if (Lv[i].empty() || Rv[i].empty()) return 0;
  int mb = std::max(H, mbits), bwb = 40 - mb; u64 N = 1ULL << (mb - H), bw = 1ULL << bwb;
  // A0[a][hc][j]: lefts with a'=a, clamped height hc, bucket j
  std::vector<i128> Q0((size_t)(ROWS + 1) * (KH + 1) * (N + 1), 0), Q1(Q0.size(), 0);
  auto at = [&](std::vector<i128>& Q, int k, int hc, u64 j) -> i128& { return Q[((size_t)k * (KH + 1) + hc) * (N + 1) + j]; };
  std::vector<i128> A0((size_t)ROWS * (KH + 1) * N, 0);
  for (auto& x : Lv[i]) {
    int a = (x.c - pivot) / g; assert(a >= 0 && a < ROWS);
    int hc = std::min(KH, x.h); u64 bk = (x.res >> bwb) & (N - 1);
    A0[((size_t)a * (KH + 1) + hc) * N + bk] += 1;
  }
  // suffix over heights, prefix over buckets, prefix over a (k = number of a-rows included)
  for (int a = 0; a < ROWS; a++) {
    for (int hc = KH - 1; hc >= 0; hc--) for (u64 j = 0; j < N; j++)
      A0[((size_t)a * (KH + 1) + hc) * N + j] += A0[((size_t)a * (KH + 1) + hc + 1) * N + j];
    for (int hc = 0; hc <= KH; hc++) for (u64 j = 0; j < N; j++) {
      i128 v = A0[((size_t)a * (KH + 1) + hc) * N + j];
      at(Q0, a + 1, hc, j + 1) = at(Q0, a, hc, j + 1) + v;   // temporarily per-bucket
      at(Q1, a + 1, hc, j + 1) = at(Q1, a, hc, j + 1) + v * a;
    }
  }
  for (int k = 1; k <= ROWS; k++) for (int hc = 0; hc <= KH; hc++) for (u64 j = 1; j <= N; j++) {
    at(Q0, k, hc, j) += at(Q0, k, hc, j - 1); at(Q1, k, hc, j) += at(Q1, k, hc, j - 1);
  }
  i128 tot = 0; int dfi = f[i + 1] - f[i];
  for (auto& y : Rv[i]) {
    int need = std::max(0, y.h + 1 - dfi), hq = std::min(KH, need);
    long long num = (long long)Atot - pivot - y.c; assert(num > 0);
    long long tp = (num + g - 1) / g; int k = (int)std::min<long long>(tp, ROWS);
    u64 st = (u64)0 - hi - y.res - (u64)n; u64 len = hi - lo + (u64)n;
    u64 cnt = (((st & (bw - 1)) + len) >> bwb) + 1;   // buckets touched by [st, st+len]
    u64 j0 = (st >> bwb) & (N - 1), full = cnt / N, rem = cnt % N;
    auto rng = [&](std::vector<i128>& Q) -> i128 {
      i128 s = (i128)full * at(Q, k, hq, N);
      if (j0 + rem <= N) s += at(Q, k, hq, j0 + rem) - at(Q, k, hq, j0);
      else s += at(Q, k, hq, N) - at(Q, k, hq, j0) + at(Q, k, hq, j0 + rem - N);
      return s; };
    i128 w = (i128)tp * rng(Q0) - rng(Q1); assert(w >= 0);
    tot += w * g;
  }
  return tot;
}
int main(int argc, char** argv) {
  int c0 = 0, c1 = 1 << 30; if (argc > 2) { c0 = atoi(argv[1]); c1 = atoi(argv[2]); }
  std::cin >> n >> T >> b >> slope >> top >> S >> ncells;
  Atot = T + (n + 1) * b; pivot = Atot / 2;
  for (int h = 0; h < MH; h++) phi[h] = std::min<long long>(T, (long long)slope * h);
  assert(phi[top] < T && (n + 1) * (S / 4) >= T && n * b > pivot);
  for (int cell = 0; cell < ncells; cell++) {
    u64 z, w; std::cin >> z >> w >> lo >> hi;
    for (int j = 0; j <= n; j++) std::cin >> f[j];
    for (int j = 0; j <= n; j++) { maxh[j] = top + f[j] - j; assert(maxh[j] < MH - 1);
      for (int h = 0; h < 16; h++) std::cin >> cost[j][h];
      for (int h = 16; h < MH; h++) cost[j][h] = cost[j][15];
      assert(cost[j][0] == 0 && cost[j][1] >= S / 4 && cost[j][15] <= S); }
    for (int j = 0; j < n; j++) for (int h = 0; h <= maxh[j]; h++) { unsigned long long v; std::cin >> v; term[j][h] = v; }
    assert(std::cin);
    if (cell < c0 || cell >= c1) continue;
    // exact minima over all legal predecessors / successors
    for (int h = 0; h < MH; h++) fwdmin[0][h] = h <= top ? phi[h] : INF;
    for (int i = 1; i <= n; i++) { int d = f[i] - f[i - 1];
      for (int H = 0; H < MH; H++) { long long m = INF;
        for (int h = std::max(0, H + 1 - d); h < MH; h++) if (fwdmin[i - 1][h] < INF) m = std::min(m, fwdmin[i - 1][h] + cost[i - 1][h]);
        fwdmin[i][H] = m; } }
    for (int h = 0; h < MH; h++) bwdmin[n][h] = -phi[h];
    for (int i = n - 1; i >= 0; i--) { int d = f[i + 1] - f[i];
      for (int h = 0; h < MH; h++) { long long m = INF;
        for (int H = 0; H <= h + d - 1 && H < MH; H++) m = std::min(m, cost[i + 1][H] + bwdmin[i + 1][H]);
        bwdmin[i][h] = m; } }
    mbits = 1; while (((hi - lo) << mbits) < (4ULL << 40)) mbits++;
    for (int h = 0; h <= top; h++) goL(0, h, phi[h], 0);
    u64 nl = 0, nr = 0; for (int i = 0; i < n; i++) nl += Lv[i].size();
    i128 deficit = 0;
    for (int H = 0; H <= maxh[n]; H++) {
      if (fwdmin[n][H] >= INF || fwdmin[n][H] + cost[n][H] - phi[H] >= T) continue;
      assert(H < 40);
      goR(n, H, -phi[H], 1ULL << (39 - H));
      for (int i = 0; i < n; i++) { nr += Rv[i].size(); deficit += joinsplit(i, H); Rv[i].clear(); Rv[i].shrink_to_fit(); }
    }
    printf("%d %llu %llu %llu %llu %llu\n", cell, (unsigned long long)z, (unsigned long long)nl, (unsigned long long)nr,
           (unsigned long long)(deficit >> 64), (unsigned long long)deficit);
    fflush(stdout);
    for (int i = 0; i < n; i++) { Lv[i].clear(); Lv[i].shrink_to_fit(); }
  }
}
