# Independent check of Sections 3 and 4 of "Synchronized pairs in the Collatz map" (review candidate 3):
# the weights, the displacement identity, the height bounds, the merger lemma, the first-meeting theorem, the
# trade-off and the cumulative bound, recomputed from the definitions in exact rational arithmetic
# (logarithms in floating point), on the populations at four cutoffs and on the worked example of Section 4.5.
# Usage: python3 sec34_check.py
import itertools, random
from collections import defaultdict
from fractions import Fraction as Fr
from math import log, exp, e, tanh

Q = Fr(17, 50)
TOL = 1e-9

def T(v): return v // 2 if v % 2 == 0 else (3 * v + 1) // 2

class Population:
    def __init__(self, t, Y, Z):
        self.t, self.Y, self.Z = t, Y, Z
        self.val, self.J = {}, {}
        for v in range(1, Z + 1):
            vs, js = [v], [0]
            for _ in range(t):
                js.append(js[-1] + (vs[-1] & 1)); vs.append(T(vs[-1]))
            self.val[v], self.J[v] = vs, js
        self.G = {v for v in range(1, Y + 1) if v % 3 == 2}
        self.groups = []
        for k in range(t + 1):
            d = defaultdict(list)
            for v in range(1, Z + 1): d[self.label(v, k)].append(v)
            self.groups.append(d)
        # the weights of Section 2, with the invariant checked on every group at every time
        f = [{v: Fr(1 if v in self.G else 0) for v in range(1, Z + 1)}]
        self.maxkids = 0
        for k in range(1, t + 1):
            fk = {}
            for lab, B in self.groups[k].items():
                kids = defaultdict(list)
                for v in B: kids[self.label(v, k - 1)].append(v)
                self.maxkids = max(self.maxkids, len(kids))
                for kl, D in kids.items(): assert D == self.groups[k - 1][kl]          # a child is a whole earlier group
                den = sum(self.omega(D) for D in kids.values())
                gam = self.omega(B) / den if den != 0 else Fr(1)
                assert 0 <= gam <= 1
                for v in B: fk[v] = f[k - 1][v] * gam
                assert sum(fk[v] for v in B) == self.omega(B)
            f.append(fk)
        self.f = f
    def label(self, v, k): return (self.val[v][k], self.J[v][k])
    def group(self, v, k): return self.groups[k][self.label(v, k)]
    def chi(self, B): return (sum(1 for v in B if v in self.G) - Q * len(B)) / (1 - Q)
    def omega(self, B): return max(self.chi(B), Fr(0))
    def A(self, v, k):
        return sum((Fr(2 ** i, 3 ** self.J[v][i]) for i in range(k) if self.val[v][i] & 1), Fr(0)) / 3
    def first_meeting(self, x, y):
        return next(k for k in range(self.t + 1) if self.label(x, k) == self.label(y, k))

def entropy(p): return -sum(x * log(x) for x in p if x > 0)

def check(pop, X, name):
    t, Y, Z, f = pop.t, pop.Y, pop.Z, pop.f
    F = f[t]
    marked = lambda v: pop.val[v][t] > 2
    S = [v for v in sorted(pop.G) if marked(v)]
    out = [f"== {name}: t = {t}, X = {X}, Y = {Y}, Z = {Z}; favorable marked integers {len(S)}; "
           f"largest number of earlier groups in one group {pop.maxkids}"]
    # Section 2 again: R as the pair sum and as the sum of the r_i^2
    pairs = [(x, y) for x in S for y in S if pop.label(x, t) == pop.label(y, t) and F[x] * F[y] > 0]
    R = sum(F[x] * F[y] for x, y in pairs)
    g, nZ = defaultdict(int), defaultdict(int)
    for v in S: g[pop.label(v, t)] += 1
    for v in range(1, Z + 1):
        if marked(v): nZ[pop.label(v, t)] += 1
    assert R == sum((max(g[i] - Q * nZ[i], 0) / (1 - Q)) ** 2 for i in g)
    if X is not None:
        mk = [v for v in range(1, X + 1) if marked(v)]
        N = len(mk); cnt = defaultdict(int)
        for v in mk: cnt[pop.label(v, t)] += 1
        C = sum(n * n for n in cnt.values()); M = Fr(C, N)
        for v in S: assert (2 * v - 1) % 3 == 0 and (2 * v - 1) // 3 in mk       # the odd predecessor is marked, at most X
    else:
        N = C = M = None
    out.append(f"   pairs {len(pairs)}, R = {R}" + (f", N = {N}, C = {C}, R/C = {float(R / C):.5f}" if C else ""))
    if not pairs:
        return out
    # ---- Section 3: displacement identity, gap, width and geometric bounds
    mu = {p: float(F[p[0]] * F[p[1]] / R) for p in pairs}
    Lam = lambda v: -log(float(F[v]))
    L_E = sum(m * (Lam(x) + Lam(y)) for (x, y), m in mu.items())
    muP, joint = defaultdict(float), defaultdict(float)
    for (x, y), m in mu.items():
        a = min(x, y); muP[a] += m; joint[(a, (y - x) // 3)] += m
    assert len(joint) == len(pairs)                                             # (P, D) determines the pair
    H_PD = entropy(joint.values()); H_P = entropy(muP.values()); H_cond = H_PD - H_P
    assert abs(H_PD - (log(float(R)) + L_E)) < TOL                              # H(x, y) = log R_E + L_E
    if N:
        K_E = log(N) - H_P
        assert abs(H_cond - (log(float(R / C * M)) + K_E + L_E)) < TOL          # display (3.1)
    worst_gap = 0
    EA = 0.0; ElogW = 0.0
    diag = {x for (x, y) in pairs if x == y}
    for (x, y), m in mu.items():
        a, b = min(x, y), max(x, y); h = pop.first_meeting(x, y)
        assert (h == 0) == (x == y) and h <= t
        Aa, Ab = pop.A(a, h), pop.A(b, h)
        assert b - a == Aa - Ab and b - a <= Aa                                # display (3.4)
        EA += m * float(Aa)
        w = int(min(Fr(Y - a), pop.A(a, t)) // 3); W = 2 * w + (1 if a in diag else 0)
        assert abs(y - x) // 3 <= w and W >= 1
        ElogW += m * log(W)
    assert H_cond <= ElogW + TOL                                                # (3.5)
    for lam in (0.05, 0.2, 1.0, 3.0):
        assert H_cond <= log(1 / tanh(lam / 2)) + lam / 3 * EA + TOL            # (3.6)
    # distinct pairs only: reciprocal heights
    dist = [p for p in pairs if p[0] != p[1]]
    if dist:
        Rd = sum(F[x] * F[y] for x, y in dist); mud = {p: float(F[p[0]] * F[p[1]] / Rd) for p in dist}
        m_abs = sum(m * abs(y - x) / 3 for (x, y), m in mud.items())
        mP, jn = defaultdict(float), defaultdict(float)
        for (x, y), m in mud.items():
            a = min(x, y); mP[a] += m; jn[(a, (y - x) // 3)] += m
        Hc = entropy(jn.values()) - entropy(mP.values())
        assert Hc <= log(2 * e * m_abs) + TOL
        ES = 0.0
        for (x, y), m in mud.items():
            a, b = min(x, y), max(x, y); h = pop.first_meeting(x, y)
            Sh = sum(Fr(1, pop.val[a][i]) for i in range(h) if pop.val[a][i] & 1)
            assert float(Sh) >= 3 * log(b / a) - TOL and 3 * log(b / a) >= 3 * (b - a) / b - TOL and Fr(3 * (b - a), b) >= Fr(9 * abs(y - x), 3 * Y)
            ES += m * float(Sh)
        assert ES >= 9 / (2 * e * Y) * exp(Hc) - TOL                           # (3.7), with exp(H) for its right side
    out.append(f"   Section 3: displacement identity, gap identity on {len(pairs)} pairs, width and geometric bounds, "
               f"reciprocal heights on {len(dist)} distinct pairs: hold; H(D|P) = {H_cond:.4f} <= E log W = {ElogW:.4f}")
    # ---- Section 4.1: mergers along the path of every starting integer with positive weight
    nmerge = npos = nneg = 0
    xs = {}
    for a in S:
        if F[a] == 0: continue
        xa = {}
        for i in range(1, t + 1):
            prev = pop.group(a, i - 1); cur = pop.group(a, i)
            other = [v for v in cur if v not in set(prev)]
            if other: assert len({pop.label(v, i - 1) for v in other}) == 1     # the other child is one earlier group
            den = pop.omega(prev); assert den > 0
            x = pop.chi(other) / den; assert x > -1
            assert pop.omega(cur) == den * (1 + x)
            xa[i] = x
            if other: nmerge += 1; npos += x > 0; nneg += x < 0
        xs[a] = xa
        for k in range(t + 1):
            neg = Fr(1); posp = Fr(1)
            for i in range(1, k + 1):
                if xa[i] < 0: neg *= 1 + xa[i]
                if xa[i] > 0: posp *= 1 + xa[i]
            assert f[k][a] == neg                                               # display (4.1)
            assert pop.omega(pop.group(a, k)) == posp * f[k][a]                 # display (4.2)
            for eps in (0.1, 0.5):
                big = sum(1 for i in range(1, k + 1) if abs(xa[i]) >= eps)
                eta = float(f[k][a]); B = len(pop.group(a, k))
                assert big <= log(B / eta) / log(1 + eps) + log(1 / eta) / (-log(1 - eps)) + TOL    # (4.3)
    out.append(f"   Lemma 4.1: {len(xs)} starting integers with positive weight, {nmerge} mergers on their paths "
               f"({npos} with positive excess, {nneg} with negative): both product formulas and the count bound hold")
    # ---- Section 4.2: first meetings
    inc = [(a, b) for (a, b) in pairs if a < b]
    if not inc:
        out.append("   no increasing pair: Theorem 4.2 has nothing to check here"); return out
    RE = sum(F[a] * F[b] for a, b in inc)
    assert R == sum(F[a] ** 2 for a in S) + 2 * RE                              # R = Delta_f + 2 R_E
    z = defaultdict(lambda: defaultdict(Fr)); sums = defaultdict(lambda: defaultdict(Fr))
    for a, b in inc:
        h = pop.first_meeting(a, b)
        assert b in pop.group(a, h) and b not in pop.group(a, h - 1)
        z[a][h] += f[h - 1][b]; sums[a][h] += F[a] * F[b]
        assert F[a] * F[b] == f[h - 1][a] * f[h - 1][b] * (F[a] / f[h - 1][a]) ** 2
    c = lambda a, i: F[a] ** 2 / f[i - 1][a]
    def u(a, i):
        prev = set(pop.group(a, i - 1)); return pop.omega([v for v in pop.group(a, i) if v not in prev])
    dplus = lambda a, i: int(min(Fr(Y - a), pop.A(a, i)) // 3)
    nchk = 0; slack_u = slack_d = 0
    for a in z:
        tot = Fr(0)
        for s in range(1, t + 1):
            zs = z[a].get(s, Fr(0)); tot += zs
            assert sums[a].get(s, Fr(0)) == c(a, s) * zs                        # display (4.4)
            assert 0 <= zs <= u(a, s) and tot <= dplus(a, s)                    # display (4.5)
            nchk += 1
    muI = {p: float(F[p[0]] * F[p[1]] / RE) for p in inc}
    ma, mah = defaultdict(float), defaultdict(float)
    Lstar = 0.0; Elogz = 0.0; Elogmin = 0.0
    for (a, b), m in muI.items():
        h = pop.first_meeting(a, b); ma[a] += m; mah[(a, h)] += m
        Lstar += m * (-log(float(f[h - 1][a])) + 2 * (-log(float(F[a])) + log(float(f[h - 1][a]))))
        Elogz += m * log(float(z[a][h])); Elogmin += m * log(float(min(u(a, h), Fr(dplus(a, h)))))
    Hh = entropy(mah.values()) - entropy(ma.values())
    line = f"   Theorem 4.2: {len(inc)} increasing pairs, {len(z)} smaller members, {nchk} (member, time) cases: displays (4.4) and (4.5) hold"
    if N:
        KE = log(N) - entropy(ma.values())
        lhs = log(float(RE / C * M)) + KE + Lstar
        assert abs(lhs - (Hh + Elogz)) < TOL and lhs <= Hh + Elogmin + TOL      # displays (4.6) and (4.7)
        line += f"; (4.6) holds with both sides {lhs:.6f}; (4.7): right side {Hh + Elogmin:.6f}"
        # Corollary 4.4, the chain before Theorem 2.1 is applied
        for eps in (0.1, 0.3, 0.5):
            r_E = 0.0
            for (a, b), m in muI.items():
                h = pop.first_meeting(a, b)
                r_E += m * (sum(1 for i in range(1, h) if xs[a][i] <= -eps) + 2 * sum(1 for i in range(h, t + 1) if xs[a][i] <= -eps))
            assert float(RE) / N <= exp(-KE) * exp(Hh) * exp(Elogmin) * (1 - eps) ** r_E + TOL
        # Corollary 4.3 with the extreme values of its parameters on this population
        alpha = len(ma) / N; Jmax = max(sum(1 for (a2, h) in mah if a2 == a) for a in ma)
        Bmax = 0; dmax = Fr(0); mmax = 0; Vmin = None
        for (a, b) in inc:
            h = pop.first_meeting(a, b); prev = set(pop.group(a, h - 1)); oth = [v for v in pop.group(a, h) if v not in prev]
            Bmax = max(Bmax, len(oth)); dmax = max(dmax, Fr(sum(1 for v in oth if v in pop.G), len(oth)) - Q)
            odds = [pop.val[a][i] for i in range(h) if pop.val[a][i] & 1]
            mmax = max(mmax, len(odds)); Vmin = min(odds) if Vmin is None and odds else (min(Vmin, min(odds)) if odds else Vmin)
        for eps in (0.1, 0.5):
            r = sum(m * (sum(1 for i in range(1, pop.first_meeting(a, b)) if xs[a][i] <= -eps)
                         + 2 * sum(1 for i in range(pop.first_meeting(a, b), t + 1) if xs[a][i] <= -eps)) for (a, b), m in muI.items())
            bound = alpha * Jmax / float(M) * (1 - eps) ** r * min(Bmax * float(dmax) / float(1 - Q), Y / 3 * (exp(mmax / (3 * Vmin)) - 1))
            assert float(RE / C) <= bound + TOL
        line += "; the chains of Corollaries 4.3 and 4.4 hold"
    out.append(line)
    # ---- Section 4.4: the cumulative bound on the same data
    worse = 0; tot_opt = Fr(0); tot_sep = Fr(0); tot_act = Fr(0)
    for a in z:
        us = [None] + [u(a, i) for i in range(1, t + 1)]; ds = [0] + [dplus(a, i) for i in range(1, t + 1)]
        cs = [None] + [c(a, i) for i in range(1, t + 1)]
        assert all(cs[i] <= cs[i + 1] for i in range(1, t))
        P = [Fr(0)]
        for s in range(1, t + 1): P.append(min(Fr(ds[s]), P[-1] + us[s]))
        Tst = [None] + [min(P[t], sum(us[i:], Fr(0))) for i in range(1, t + 1)] + [Fr(0)]
        opt = sum(cs[i] * (Tst[i] - Tst[i + 1]) for i in range(1, t + 1))
        assert opt == cs[1] * Tst[1] + sum((cs[i] - cs[i - 1]) * Tst[i] for i in range(2, t + 1))
        act = sum(cs[i] * z[a].get(i, Fr(0)) for i in range(1, t + 1))
        sep = sum(cs[i] * min(us[i], Fr(ds[i])) for i in range(1, t + 1))
        assert act <= opt <= sep
        tot_opt += opt; tot_sep += sep; tot_act += act
    out.append(f"   Theorem 4.5: actual weight of the increasing pairs {float(tot_act):.4f} <= cumulative bound {float(tot_opt):.4f} "
               f"<= the bounds applied separately {float(tot_sep):.4f}")
    return out

def cutoff(t):
    """the least maximizer of C(U) / U^3 at deadline t, as in sec2_check.py"""
    U = 1 << 12
    while True:
        cnt = {}; C = 0; best = (0, 1); X = 0
        for v in range(1, U + 1):
            x, j = v, 0
            for _ in range(t): j += x & 1; x = T(x)
            if x > 2:
                n = cnt.get((x, j), 0); C += 2 * n + 1; cnt[(x, j)] = n + 1
            if C * best[1] > best[0] * v ** 3: best = (C, v ** 3); X = v
        if X and Fr(best[1], best[0]) <= U: return X
        U *= 4

if __name__ == "__main__":
    for t in (17, 20, 72, 80, 90):
        X = cutoff(t); Y = (3 * X + 1) // 2; Z = 501 * Y // 500
        print("\n".join(check(Population(t, Y, Z), X, "population at the cutoff")))
    # the worked example of Section 4.5
    pop = Population(26, 1268, 1268); a = 1265; F = pop.f[26]
    print("\n".join(check(pop, None, "fixed interval of Section 4.5")))
    rows = []
    for i in range(1, 27):
        prev = set(pop.group(a, i - 1)); oth = [v for v in pop.group(a, i) if v not in prev]
        if oth: rows.append((i, len(oth), sum(1 for v in oth if v in pop.G), pop.chi(oth), pop.f[i][a]))
    print("   mergers on the path of 1265 (time, size of the joining group, its members in G, chi, weight after):")
    for r in rows: print("     ", r[0], r[1], r[2], r[3], r[4])
    partners = [b for b in sorted(pop.G) if b > a and pop.val[b][26] > 2 and pop.label(b, 26) == pop.label(a, 26)]
    c = lambda i: F[a] ** 2 / pop.f[i - 1][a]
    us = [None] + [pop.omega([v for v in pop.group(a, i) if v not in set(pop.group(a, i - 1))]) for i in range(1, 27)]
    ds = [0] + [int(min(Fr(pop.Y - a), pop.A(a, i)) // 3) for i in range(1, 27)]
    P = [Fr(0)]
    for s_ in range(1, 27): P.append(min(Fr(ds[s_]), P[-1] + us[s_]))
    Tst = [None] + [min(P[26], sum(us[i:], Fr(0))) for i in range(1, 27)] + [Fr(0)]
    print(f"   positive u_i at times {[i for i in range(1, 27) if us[i] > 0]}; d_10 = {ds[10]}, d_18 = {ds[18]}; P_t = {P[26]}; "
          f"cumulative bound {sum(F[a] ** 2 / pop.f[i - 1][a] * (Tst[i] - Tst[i + 1]) for i in range(1, 27))}")
    print(f"   larger favorable integers: {[b for b in sorted(pop.G) if b > a]}; partners {partners}; first meeting "
          f"{[pop.first_meeting(a, b) for b in partners]}; c_10 = {c(10)}, c_18 = {c(18)}; "
          f"pair weight {[F[a] * F[b] for b in partners]}; separate bounds {c(10) * Fr(16, 33) + c(18)}; "
          f"all of the joining group at 18 below 1265: {all(v < a for v in pop.group(a, 18) if v not in set(pop.group(a, 17)))}")
    # Theorem 4.5: the claimed maximum against exhaustive search on a grid (the constraints are totally unimodular,
    # so with data in quarters the maximum is attained at a point in quarters)
    rng = random.Random(45); n = 0
    for _ in range(400):
        tt = rng.randint(2, 4)
        us = [Fr(rng.randint(0, 8), 4) for _ in range(tt)]
        ds = sorted(Fr(rng.randint(0, 12), 4) for _ in range(tt))
        cs = sorted(Fr(rng.randint(1, 20), 20) for _ in range(tt))
        P = [Fr(0)]
        for s in range(tt): P.append(min(ds[s], P[-1] + us[s]))
        Tst = [min(P[tt], sum(us[i:], Fr(0))) for i in range(tt)] + [Fr(0)]
        opt = sum(cs[i] * (Tst[i] - Tst[i + 1]) for i in range(tt))
        best = Fr(0)
        for zz in itertools.product(*[[Fr(k, 4) for k in range(int(us[i] * 4) + 1)] for i in range(tt)]):
            if all(sum(zz[:s + 1]) <= ds[s] for s in range(tt)): best = max(best, sum(cs[i] * zz[i] for i in range(tt)))
        assert best == opt; n += 1
    print(f"== Theorem 4.5 against exhaustive search: the formula equals the true maximum in all {n} random instances")
    # the same with bounds d_i that need not increase: the proof does not use their monotonicity
    n = 0
    for _ in range(400):
        tt = rng.randint(2, 4)
        us = [Fr(rng.randint(0, 8), 4) for _ in range(tt)]
        ds = [Fr(rng.randint(0, 12), 4) for _ in range(tt)]
        cs = sorted(Fr(rng.randint(1, 20), 20) for _ in range(tt))
        P = [Fr(0)]
        for s in range(tt): P.append(min(ds[s], P[-1] + us[s]))
        Tst = [min(P[tt], sum(us[i:], Fr(0))) for i in range(tt)] + [Fr(0)]
        opt = sum(cs[i] * (Tst[i] - Tst[i + 1]) for i in range(tt))
        best = Fr(0)
        for zz in itertools.product(*[[Fr(k, 4) for k in range(int(us[i] * 4) + 1)] for i in range(tt)]):
            if all(sum(zz[:s + 1]) <= ds[s] for s in range(tt)): best = max(best, sum(cs[i] * zz[i] for i in range(tt)))
        assert best == opt; n += 1
    print(f"== the same with bounds d_i in any order: equal in all {n} random instances")
