// Reviewer's independent check of W54/W55's "first length 31" (equal odd counts, start 3 mod 8).
// Enumerate every passing parity word (3^{A_j} > 2^j for all 1<=j<=n) of length n<=CAP by breadth-first
// lifting of the least positive representative r (r in [0,2^n), r=0 read as 2^n; the endpoint of the
// class is X + 3^a k for r + 2^n k).  Two words with the same odd count a and endpoints congruent mod 3^a
// meet at SOME lift (the longer start grows by 2^n per unit, the shorter by 2^m < 2^n, so eventually
// 0 < y < z).  So, unlike W55's forward counter (which tests only k = 0), this counts meetings at any lift.
// Memory-lean: one depth-first pass per odd count a, storing only words whose final odd count is a.
// For each length n we report: passing words, words 3 mod 8, words 3 mod 8 with a shorter same-key partner
// (any lift), and with the k=0 certificate 0 < y < r.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>
typedef long long ll; typedef __int128 L;
struct W { ll r, x; int a; };
struct K { ll key; int n; ll r, x; };   // key = endpoint mod 3^a (a stored separately by bucket)
int main(int argc, char** argv) {
  int CAP = argc > 1 ? atoi(argv[1]) : 31;
  ll p3[40]; p3[0] = 1; for (int i = 1; i < 40; i++) p3[i] = p3[i-1]*3;
  std::vector<K> B;
  int goal = 0;
  // depth-first: state after n steps: r (least rep, bits < n), x = T^n(r), a odd count
  struct F { ll r, x; int n, a; };
  std::vector<F> st;
  std::vector<ll> live(CAP+1,0), fam(CAP+1,0), famAny(CAP+1,0), famK0(CAP+1,0), anyAll(CAP+1,0);
  ll firstWitness[4] = {0,0,0,0};
  for (int a = 1; a <= CAP; a++) {
    goal = a; B.clear(); st.clear(); st.push_back({0, 0, 0, 0});
    while (!st.empty()) {
      F f = st.back(); st.pop_back();
      if (f.n > 0 && f.a == goal) B.push_back({f.x % p3[goal], f.n, f.r, f.x});
      if (f.n == CAP) continue;
      for (int bit = 0; bit < 2; bit++) {
        int n = f.n + 1; ll r = f.r + ((ll)bit << f.n); ll x = f.x + bit*p3[f.a];
        int aa = f.a; ll y;
        if (x & 1) { aa++; y = (3*x+1)/2; } else y = x/2;
        if ((L)p3[aa] <= ((L)1 << n)) continue;   // must pass at step n
        if (aa > goal || n + (goal - aa) > CAP) continue;
        st.push_back({r, y, n, aa});
      }
    }
    std::sort(B.begin(), B.end(), [](const K& u, const K& v){ return u.key != v.key ? u.key < v.key : u.n < v.n; });
    size_t lo = 0;
    for (size_t i = 0; i < B.size(); i++) {
      if (B[lo].key != B[i].key) lo = i;
      auto& w = B[i]; live[w.n]++;
      ll R = w.r ? w.r : (1LL << w.n);
      bool is3 = (R % 8 == 3) && w.n >= 3;
      if (is3) fam[w.n]++;
      bool any = B[lo].n < w.n, k0 = false;
      if (any) anyAll[w.n]++;
      if (any && is3) {
        famAny[w.n]++;
        for (size_t j = lo; j < i && B[j].n < w.n; j++) {
          ll S = B[j].r ? B[j].r : (1LL << B[j].n);
          L yy = (L)S + (L)((w.x - B[j].x) / p3[a]) * ((L)1 << B[j].n);
          if (yy > 0 && yy < R) { k0 = true; break; }
        }
        if (k0) famK0[w.n]++;
        if (!firstWitness[0]) {   // smallest lift k making 0 < y < z, for the first family hit
          ll S = B[lo].r ? B[lo].r : (1LL << B[lo].n);
          L z = R, y = (L)S + (L)((w.x - B[lo].x) / p3[a]) * ((L)1 << B[lo].n);
          while (y <= 0 || y >= z) { y += (L)1 << B[lo].n; z += (L)1 << w.n; }
          firstWitness[0] = w.n; firstWitness[1] = (ll)z; firstWitness[2] = B[lo].n; firstWitness[3] = (ll)y;
        }
      }
    }
  }
  printf("n live any_meeting family3 family3_any_lift family3_k0\n");
  for (int n = 3; n <= CAP; n++) printf("%d %lld %lld %lld %lld %lld\n", n, live[n], anyAll[n], fam[n], famAny[n], famK0[n]);
  printf("first family witness: n=%lld z=%lld m=%lld y=%lld\n", firstWitness[0], firstWitness[1], firstWitness[2], firstWitness[3]);
}
