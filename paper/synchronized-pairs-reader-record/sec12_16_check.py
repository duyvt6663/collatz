#!/usr/bin/env python3
"""Sections 12 to 16 of "Synchronized pairs in the Collatz map" (version 1.0, review candidate 3):
an independent check of the statements and of every number quoted there.

Usage: python3 sec12_16_check.py        (needs numpy and scipy; every quoted number is checked in exact arithmetic)

Written from the text of the paper alone. The paper's own programs were not read.
"""
import sys, random, itertools
from collections import defaultdict
from fractions import Fraction as Fr
from math import log, sqrt
import numpy as np
from scipy.optimize import linprog, minimize, LinearConstraint

INF = float('inf')
def say(*a): print(" ".join(str(x) for x in a), flush=True)
def T(v): return v // 2 if v % 2 == 0 else (3 * v + 1) // 2

# =========================================================================================================
# The complete group of Section 12.2:  P = {x >= 1 : T^41 x = 11, J_41(x) = 18}
# =========================================================================================================
H, END = 41, (11, 18)

def inverse_group():
    """The rule in the proof of Proposition 13.4: step back from (11, 18)."""
    level = {END}
    for i in range(H, 0, -1):
        nxt = set()
        for v, j in level:
            nxt.add((2 * v, j))
            if v % 3 == 2: nxt.add(((2 * v - 1) // 3, j - 1))
        level = {(v, j) for v, j in nxt if 0 <= j <= i - 1}
    return sorted(v for v, j in level)

def forward_group():
    """The definition itself: every x up to 11 * 2^41 / 3^18 (a member is at most its corrected position)."""
    out = []
    for v in range(1, END[0] * 2 ** H // 3 ** END[1] + 1):
        x, j = v, 0
        for _ in range(H): j += x & 1; x = T(x)
        if (x, j) == END: out.append(v)
    return out

class Group:
    """The tree of groups of P: one node per time 0..41 and label; the leaves are the singletons at time 0."""
    def __init__(self, P):
        self.P = P; self.lab = {}
        groups = [defaultdict(list) for _ in range(H + 1)]
        for x in P:
            labs, v, j = [], x, 0
            for i in range(H + 1):
                labs.append((v, j)); groups[i][(v, j)].append(x); j += v & 1; v = T(v)
            self.lab[x] = labs
        self.id = {}; self.key = []; self.mem = []
        for i in range(H + 1):                                  # numbered by time: a parent has a larger number
            for lb in sorted(groups[i]):
                self.id[(i, lb)] = len(self.key); self.key.append((i, lb)); self.mem.append(groups[i][lb])
        self.n = len(self.key); self.root = self.n - 1; self.nl = len(P)
        self.path = {x: [self.id[(i, self.lab[x][i])] for i in range(H + 1)] for x in P}
        self.par = [-1] * self.n
        for x in P:
            for i in range(H): self.par[self.path[x][i]] = self.path[x][i + 1]
        self.kids = [[] for _ in range(self.n)]
        for a, b in enumerate(self.par):
            if b >= 0: self.kids[b].append(a)
        self.fav = [sum(1 for y in m if y % 3 == 2) for m in self.mem]
        self.raw = [625 * f - 216 * len(m) for f, m in zip(self.fav, self.mem)]      # display (11.4) before the positive part
        self.cap = [max(r, 0) for r in self.raw]
        self.Q = {x: [Fr(2 ** i, 3 ** self.lab[x][i][1]) for i in range(H + 1)] for x in P}
        self.anc = [INF] * self.n                               # least capacity strictly above a node
        for a in range(self.n - 2, -1, -1): self.anc[a] = min(self.anc[self.par[a]], self.cap[self.par[a]])
        self.memo = {}; self.cmemo = {}
    def node(self, i, lb): return self.id[(i, lb)]
    # ---- upper capacities only -----------------------------------------------------------------------
    def u(self, E):
        """u(E) = U(P, E) of display (13.1): the root bound when only the leaves of E are allowed."""
        E = frozenset(E); r = self.memo.get(E)
        if r is None:
            cur = {}
            for x in E:
                a = self.path[x][0]
                if self.cap[a]: cur[a] = self.cap[a]
            for _ in range(H):
                nxt = {}
                for a, val in cur.items():
                    b = self.par[a]; nxt[b] = nxt.get(b, 0) + val
                cur = {b: min(val, self.cap[b]) for b, val in nxt.items() if self.cap[b]}
            r = self.memo[E] = cur.get(self.root, 0)
        return r
    def Unodes(self, S):
        """U(F, S) for every node F (zero lower bounds)."""
        S = set(S); Uv = [0] * self.n; acc = [0] * self.n
        for a in range(self.n):
            Uv[a] = (self.cap[a] if self.mem[a][0] in S else 0) if a < self.nl else min(self.cap[a], acc[a])
            if self.par[a] >= 0: acc[self.par[a]] += Uv[a]
        return Uv
    def LU(self, low, S):
        """Display (13.1) with lower bounds low[a] and the leaves outside S excluded."""
        S = set(S); L = [0] * self.n; U = [0] * self.n; aL = [0] * self.n; aU = [0] * self.n
        for a in range(self.n):
            if a < self.nl:
                inside = self.mem[a][0] in S
                L[a] = low[a] if inside else 0; U[a] = self.cap[a] if inside else 0
            else:
                L[a] = max(low[a], aL[a]); U[a] = min(self.cap[a], aU[a])
            if self.par[a] >= 0: aL[self.par[a]] += L[a]; aU[self.par[a]] += U[a]
        return L, U
    def allocate(self, L, U, total):
        """An allocation with the given root total inside the intervals, as in the proof of Theorem 13.1."""
        m = [0] * self.n; m[self.root] = total
        for a in range(self.n - 1, -1, -1):
            if self.kids[a]:
                rest = m[a] - sum(L[d] for d in self.kids[a]); assert rest >= 0
                for d in self.kids[a]:
                    add = min(rest, U[d] - L[d]); m[d] = L[d] + add; rest -= add
                assert rest == 0
        return {self.mem[a][0]: m[a] for a in range(self.nl) if m[a]}
    def masses(self, p):
        m = [0] * self.n
        for x, w in p.items():
            for a in self.path[x]: m[a] += w
        return m
    def within(self, p):
        """Recount every original group from its members and compare with its capacity."""
        return all(w >= 0 for w in p.values()) and all(
            sum(p.get(y, 0) for y in self.mem[a]) <= self.cap[a] for a in range(self.n))
    def fill(self, order, p=None, extra=()):
        """Lemma 14.1: give each leaf in turn as much as its path to the root permits (extra: pairs (set, bound))."""
        p = dict(p or {}); m = self.masses(p)
        for x in order:
            room = min(self.cap[a] - m[a] for a in self.path[x])
            for E, b in extra:
                if x in E: room = min(room, b - sum(p.get(y, 0) for y in E))
            if room > 0:
                p[x] = p.get(x, 0) + room
                for a in self.path[x]: m[a] += room
        return p
    # ---- paths restricted by initial digits (Section 14.2) ---------------------------------------------
    def classes(self, k, S):
        key = (k, frozenset(S)); r = self.cmemo.get(key)
        if r is None:
            mod = 1 << k; r = []
            for i in range(H):
                d = defaultdict(list)
                for y in key[1]: d[(self.path[y][i], y % mod)].append(y)
                r.append({kk: frozenset(v) for kk, v in d.items()})
            self.cmemo[key] = r
        return r
    def Esets(self, x, k, S):
        cl = self.classes(k, S); mod = 1 << k
        return [cl[i][(self.path[x][i], x % mod)] for i in range(H)]
    def ell(self, x, k, S):
        tot = Fr(0)
        for i, E in enumerate(self.Esets(x, k, S)):
            c = self.u(E)
            if c == 0: return INF
            tot += self.Q[x][i] / c
        return tot
    def calH(self, x, k, p):
        """The path sum of display (14.1), recounted from the positive leaf masses."""
        mod = 1 << k; px = self.path[x]; tot = Fr(0)
        for i in range(H):
            s = sum(w for y, w in p.items() if (y - x) % mod == 0 and self.path[y][i] == px[i])
            if s == 0: return INF
            tot += self.Q[x][i] / s
        return tot
    def survivors(self, S, budgets):
        """D(S) of Section 15.3: delete all failures of the individual tests together, until nothing changes."""
        S = frozenset(S); sizes = [len(S)]; self.trace = [S]
        while True:
            bad = {x for x in S if any(self.ell(x, k, S) > L for k, L in budgets.items())}
            if not bad: return S, sizes
            S = S - bad; sizes.append(len(S)); self.trace.append(S)
    def worst(self, p, budgets):
        return {k: max(self.calH(x, k, p) for x in p if p[x] > 0) for k in budgets}

def rand_alloc(g, rng, A, full=0.5):
    """A random integer allocation on A inside all capacities."""
    p = {}; m = [0] * g.n
    for x in rng.sample(sorted(A), len(A)):
        room = min(g.cap[a] - m[a] for a in g.path[x])
        w = room if rng.random() < full else rng.randint(0, room)
        if w > 0:
            p[x] = w
            for a in g.path[x]: m[a] += w
    return p

def build():
    say("== The complete group of Section 12.2")
    P = inverse_group(); assert P == forward_group()
    g = Group(P); fav = [x for x in P if x % 3 == 2]
    elig = [x for x in fav if all(g.cap[a] > 0 for a in g.path[x])]
    assert (len(P), len(fav), len(elig)) == (638, 233, 64) and g.cap[g.root] == 7817 == 625 * 233 - 216 * 638
    assert all(g.cap[g.path[x][0]] == (409 if x % 3 == 2 else 0) for x in P)
    # the corrected position: unchanged by an even step, larger by Q_i / 3 after an odd step (used in Sections 13.2 and 14.2)
    for x in P:
        for i in range(H):
            step = g.Q[x][i + 1] * g.lab[x][i + 1][0] - g.Q[x][i] * g.lab[x][i][0]
            assert step == (g.Q[x][i] / 3 if g.lab[x][i][0] & 1 else 0)
    # u(E) three ways: the recursion along the paths, the recursion on every node, and a linear program
    rng = random.Random(1); nlp = 0
    for trial in range(40):
        E = [x for x in fav if rng.random() < rng.choice((0.05, 0.3, 0.8))] if trial else elig
        assert g.u(E) == g.Unodes(E)[g.root]
        if trial < 6:
            E = [x for x in E if x in elig]; rows = defaultdict(lambda: [0.0] * len(E))
            for i, x in enumerate(E):
                for a in g.path[x]: rows[a][i] = 1.0
            keys = sorted(rows)
            res = linprog([-1.0] * len(E), A_ub=np.array([rows[a] for a in keys]), b_ub=[g.cap[a] for a in keys],
                          bounds=[(0, None)] * len(E), method="highs")
            assert abs(-res.fun - g.u(E)) < 1e-6; nlp += 1
    say(f"   638 members by stepping back from (11, 18) and again by forward iteration of every integer up to 62436; "
        f"233 congruent to 2 modulo 3; 64 with positive capacity on their whole path; {g.n} groups over the times 0 to 41; "
        f"capacity of the whole group 7817: as stated")
    say(f"   u(E) by display (13.1) agrees with a second recursion on 40 sets and with a linear program on {nlp} sets")
    return g, elig

# =========================================================================================================
# Section 12
# =========================================================================================================
def average(p, tests):
    """Tests are triples (I_b, L_b, pi_b). Returns the average, the list J and the numbers s_c."""
    A = Fr(0); J = []; s = {c: Fr(0) for c in p}
    for b, (I, L, pi) in enumerate(tests):
        Pb = sum(p[c] for c in I)
        if L < Pb: J.append(b); A += pi * L
        else:
            A += pi * Pb
            for c in I: s[c] += pi
    return A, J, s

def price(p, tests, lam):
    """The expression in display (12.4)."""
    return sum(lam[b] * tests[b][1] for b in lam) + sum(p[c] * max(0, 1 - sum(lam[b] for b in lam if c in tests[b][0])) for c in p)

def best_bound(p, tests):
    """The largest compatible W by a linear program, the least value of display (12.4) by another, and the display there."""
    cs = sorted(p); nb = len(tests)
    D = np.array([[1.0 if c in I else 0.0 for c in cs] for I, L, _ in tests]); Lv = np.array([float(L) for _, L, _ in tests])
    pv = np.array([float(p[c]) for c in cs])
    primal = linprog(-np.ones(len(cs)), A_ub=D, b_ub=Lv, bounds=[(0, x) for x in pv], method="highs")
    dual = linprog(np.concatenate([Lv, pv]), A_ub=-np.hstack([D.T, np.eye(len(cs))]), b_ub=-np.ones(len(cs)),
                   bounds=[(0, None)] * (nb + len(cs)), method="highs")
    lam = dual.x[:nb]
    return -primal.fun, dual.fun, float(lam @ Lv + pv @ np.maximum(0, 1 - D.T @ lam))

def sec12(g):
    say("== Section 12")
    rng = random.Random(12); eq = gains = 0; trials = 400
    for trial in range(trials):
        nc = rng.randint(1, 6); cs = list(range(nc)); p = {c: Fr(rng.randint(1, 40), rng.randint(1, 4)) for c in cs}
        w = {c: (p[c] if rng.random() < 0.4 else p[c] * Fr(rng.randint(0, 8), 8)) for c in cs}
        tests = []; npart = rng.randint(1, 3); theta = [Fr(rng.randint(1, 5)) for _ in range(npart)]
        for kp in range(npart):                                 # several partitions of the index set, one coefficient each
            order = cs[:]; rng.shuffle(order); i = 0
            while i < nc:
                size = rng.randint(1, 3); I = set(order[i:i + size]); i += size
                need = sum(w[c] for c in I); Pb = sum(p[c] for c in I)
                tests.append((I, rng.choice([need, need, need + Fr(rng.randint(0, 20), 4), Pb, Pb + 3]), theta[kp] / sum(theta)))
        assert all(sum(pi for I, L, pi in tests if c in I) == 1 for c in cs)
        A, J, s = average(p, tests); W = sum(w.values()); Pb = [sum(p[c] for c in I) for I, _, _ in tests]
        first = sum(tests[b][2] * (tests[b][1] - sum(w[c] for c in tests[b][0])) for b in J)
        second = sum(s[c] * (p[c] - w[c]) for c in cs)
        assert A - W == first + second and first >= 0 and second >= 0                                   # display (12.2)
        tight = all(tests[b][1] == sum(w[c] for c in tests[b][0]) for b in J if tests[b][2] > 0) and \
                all(w[c] == p[c] for c in cs if s[c] > 0)
        assert (A == W) == tight; eq += tight
        z = {b: Fr(rng.randint(0, 4), 4) * min(s[c] for c in tests[b][0]) / len(J) for b in J}          # an admissible choice
        assert all(sum(z[b] for b in J if c in tests[b][0]) <= s[c] for c in cs)
        gain = sum(z[b] * (Pb[b] - tests[b][1]) for b in J); assert W <= A - gain; gains += gain > 0    # display (12.3)
        for b in J: assert W <= A - (Pb[b] - tests[b][1]) * min(s[c] for c in tests[b][0])              # one test alone
        pr, du, fo = best_bound(p, tests); tol = 1e-7 * (1 + abs(pr))                                   # Proposition 12.2
        assert abs(pr - du) < tol and abs(fo - du) < tol and float(W) <= pr + tol and pr <= float(A) + tol
        assert price(p, tests, {b: tests[b][2] for b in J}) == A
    say(f"   Theorem 12.1 on {trials} random systems, exact arithmetic: display (12.2); equality exactly under the stated "
        f"conditions ({eq} cases of equality); display (12.3) for an admissible choice ({gains} with a positive saving); "
        f"the saving of one test alone")
    say(f"   Proposition 12.2 on the same systems: the largest compatible W (a linear program) equals the least value of "
        f"display (12.4) (a second linear program); the coefficients pi_b on J give the average")
    # Section 12.1
    assert Fr(99, 100) ** 2 * Fr(5201, 10 ** 7) == Fr(50975001, 10 ** 11)
    q = Fr(17, 50)
    assert all(Fr(99, 100) * (gF - q * n) / (1 - q) == Fr(3, 2) * gF - Fr(51, 100) * n for gF in range(9) for n in range(gF, 25))
    say("   Section 12.1: 0.99^2 x 0.0005201 = 0.00050975001 exactly; 0.99 (g - 0.34 n) / 0.66 = 1.5 g - 0.51 n")
    # Section 12.2
    x, y = 57722, 59351
    cx = {i: g.cap[g.path[x][i]] for i in (4, 19)}; cy = {i: g.cap[g.path[y][i]] for i in (4, 19)}
    assert (cx[4], cx[19], cy[4], cy[19]) == (193, 579, 409, 193) and all(g.path[x][i] != g.path[y][i] for i in (4, 19))
    assert g.cap[g.path[x][0]] == g.cap[g.path[y][0]] == 409
    p = {'xx': Fr(409 ** 2), 'yy': Fr(409 ** 2)}
    tests = [({'xx'}, Fr(cx[i] * cx[j]), Fr(1, 4)) for i in (4, 19) for j in (4, 19)] + \
            [({'yy'}, Fr(cy[i] * cy[j]), Fr(1, 4)) for i in (4, 19) for j in (4, 19)]
    A, J, s = average(p, tests)
    assert A == 197607 == Fr(2 * (193 ** 2 + 409 ** 2) + 2 * 193 * (579 + 409), 4)
    assert price(p, tests, {0: 1, 7: 1}) == 2 * 193 ** 2 == 74498 and tests[0][1] == 193 ** 2 == tests[7][1]
    pr, du, fo = best_bound(p, tests); assert abs(pr - 74498) < 1e-6 and abs(du - 74498) < 1e-6
    assert g.within({x: 193, y: 193})
    both = [a for a in range(g.n) if x in g.mem[a] and y in g.mem[a]]
    one = [a for a in range(g.n) if (x in g.mem[a]) != (y in g.mem[a])]
    assert all(g.cap[a] >= 386 for a in both) and all(g.cap[a] >= 193 for a in one)
    say(f"   Section 12.2: capacities 193, 579 (x = 57722) and 409, 193 (y = 59351) at times 4 and 19, different groups at "
        f"both times; average 197607; coefficient one on two squares gives 74498, which is the optimum of the system and is "
        f"attained by 193 units on each: every one of the {len(one)} groups holding one of them has capacity at least "
        f"{min(g.cap[a] for a in one)}, every one of the {len(both)} holding both at least {min(g.cap[a] for a in both)} "
        f"(they share a group from time {min(g.key[a][0] for a in both)}): as stated")

# =========================================================================================================
# Small random trees, for the general statements of Sections 13 to 15
# =========================================================================================================
class Tree:
    """A finite tree of groups: nodes 0..n-1, a parent has a larger number than its children."""
    def __init__(self, par, cap):
        self.par, self.cap, self.n = par, cap, len(par); self.root = self.n - 1
        self.kids = [[] for _ in par]
        for a, b in enumerate(par):
            if b >= 0: self.kids[b].append(a)
        self.leaves = [a for a in range(self.n) if not self.kids[a]]
        self.under = []
        for a in range(self.n):
            self.under.append(frozenset([a]) if not self.kids[a] else frozenset().union(*(self.under[d] for d in self.kids[a])))
        self.up = []                                            # strict ancestors
        for a in range(self.n):
            chain, b = [], par[a]
            while b >= 0: chain.append(b); b = par[b]
            self.up.append(chain)
        self.path = {x: [x] + self.up[x] for x in self.leaves}
    def LU(self, low, cap):                                     # display (13.1)
        L, U = list(low), list(cap)
        for a in range(self.n):
            if self.kids[a]:
                L[a] = max(low[a], sum(L[d] for d in self.kids[a])); U[a] = min(cap[a], sum(U[d] for d in self.kids[a]))
        return L, U
    def top(self, L, U):                                        # display (13.2)
        V = [None] * self.n; V[self.root] = U[self.root]
        for a in range(self.n - 1, -1, -1):
            for d in self.kids[a]: V[d] = min(U[d], V[a] - sum(L[e] for e in self.kids[a] if e != d))
        return V
    def caps(self, S): return [self.cap[a] if (self.kids[a] or a in S) else 0 for a in range(self.n)]
    def u(self, E): return self.LU([0] * self.n, self.caps(E))[1][self.root]
    def mass(self, p): return [sum(p.get(x, 0) for x in self.under[a]) for a in range(self.n)]
    def within(self, p): return all(m <= c for m, c in zip(self.mass(p), self.cap))
    def fill(self, order, p=None, part=None):
        p = dict(p or {}); m = self.mass(p)
        for x in order:
            room = min(self.cap[a] - m[a] for a in self.path[x])
            if part is not None: room = part(room)
            if room > 0:
                p[x] = p.get(x, 0) + room
                for a in self.path[x]: m[a] += room
        return p
    def lp(self, obj, low=None, cap=None):
        """The largest value of sum obj[x] m_x under the node bounds, by a linear program (None: no allocation)."""
        cap = self.cap if cap is None else cap; lv = self.leaves; rows, rhs = [], []
        for a in range(self.n):
            r = [1.0 if x in self.under[a] else 0.0 for x in lv]
            rows.append(r); rhs.append(float(cap[a]))
            if low is not None and low[a] > 0: rows.append([-v for v in r]); rhs.append(-float(low[a]))
        res = linprog([-float(obj.get(x, 0)) for x in lv], A_ub=np.array(rows), b_ub=np.array(rhs),
                      bounds=[(0, None)] * len(lv), method="highs")
        return -res.fun if res.status == 0 else None

def random_tree(rng, nl, capmax=9):
    par = [-1] * nl; cur = list(range(nl))
    while len(cur) > 1:
        nxt, i = [], 0
        while i < len(cur):
            size = rng.choice((2, 2, 3)) if i == 0 else rng.choice((1, 2, 2, 3))
            n = len(par)
            for a in cur[i:i + size]: par[a] = n
            par.append(-1); nxt.append(n); i += size
        cur = nxt
    if rng.random() < 0.3: par[cur[0]] = len(par); par.append(-1)        # a root with one child
    cap = [rng.randint(0, capmax) if a < nl else rng.randint(0, 3 * capmax) for a in range(len(par))]
    return Tree(par, cap)

def Phi(u, w):
    """The integral of u({x : w_x >= t}) over t > 0 (Section 15.1)."""
    levels = sorted({v for v in w.values() if v > 0}, reverse=True) + [0]
    return sum((levels[i] - levels[i + 1]) * u(frozenset(x for x in w if w[x] >= levels[i])) for i in range(len(levels) - 1))

def sec13_random():
    rng = random.Random(13); feas = infeas = ints = intfeas = budget = 0
    for trial in range(300):
        t = random_tree(rng, rng.randint(2, 7))
        low = [rng.randint(0, 4) if rng.random() < 0.3 else 0 for _ in range(t.n)]
        cap = [max(c, l) if rng.random() < 0.9 else c for c, l in zip(t.cap, low)]
        for x in t.leaves:
            if rng.random() < 0.15: low[x] = cap[x] = 0                       # an excluded leaf
        L, U = t.LU(low, cap); ok = all(l <= u_ for l, u_ in zip(L, U))
        assert ok == (t.lp({}, low, cap) is not None)                          # an allocation exists iff L <= U everywhere
        if ok:
            V = t.top(L, U); feas += 1
            for a in range(t.n): assert abs(t.lp({x: 1 for x in t.under[a]}, low, cap) - V[a]) < 1e-7
        else: infeas += 1
        # display (13.3), zero lower bounds and allowed leaves S
        S = {x for x in t.leaves if rng.random() < 0.7}; c0 = t.caps(S); L0, U0 = t.LU([0] * t.n, c0); V0 = t.top(L0, U0)
        assert all(V0[a] == min([U0[a]] + [t.cap[b] for b in t.up[a]]) for a in range(t.n))
        # Proposition 13.2
        p = t.fill(rng.sample(sorted(S), len(S)), part=lambda r: rng.randint(0, r)); m = t.mass(p)
        pos = [x for x in p if p[x] > 0]
        if pos:
            aF = [Fr(rng.randint(0, 5)) if rng.random() < 0.8 else Fr(0) for _ in range(t.n)]
            B = max(sum(aF[a] / m[a] for a in t.path[x]) for x in pos)
            Qs = {x for x in pos if rng.random() < 0.6} or {pos[0]}
            for F in range(t.n):
                if t.under[F] & Qs:
                    left = sum(aF[D] for D in range(t.n) if (D == F or F in t.up[D]) and t.under[D] & Qs)
                    assert left <= V0[F] * (B - sum(aF[A] / V0[A] for A in t.up[F])); budget += 1
    for trial in range(300):                                                   # integer allocations by enumeration
        t = random_tree(rng, rng.randint(2, 4), capmax=3)
        low = [rng.randint(0, 2) if rng.random() < 0.3 else 0 for _ in range(t.n)]; cap = list(t.cap)
        L, U = t.LU(low, cap); ok = all(l <= u_ for l, u_ in zip(L, U))
        allocs = [dict(zip(t.leaves, mm)) for mm in itertools.product(*[range(cap[x] + 1) for x in t.leaves])]
        allocs = [t.mass(q) for q in allocs]
        allocs = [mm for mm in allocs if all(low[a] <= mm[a] <= cap[a] for a in range(t.n))]
        assert ok == bool(allocs); ints += 1
        if ok:
            V = t.top(L, U); intfeas += 1
            assert all(max(mm[a] for mm in allocs) == V[a] for a in range(t.n))
            assert {mm[t.root] for mm in allocs} == set(range(L[t.root], U[t.root] + 1))
    say(f"   Theorem 13.1 on 300 random trees with real masses, against a linear program: an allocation exists exactly when "
        f"L <= U everywhere ({feas} with, {infeas} without); the largest mass of every node is display (13.2). On {ints} small "
        f"trees with integer data, by listing every integer allocation ({intfeas} with one): the same, and every integer "
        f"total between L and U at the root occurs")
    say(f"   display (13.3) on the 300 trees; Proposition 13.2, display (13.5), at {budget} nodes of random allocations")

def sec14_15_random():
    rng = random.Random(14); pre = nec = cert = feasible = pathok = second = classes = 0
    for trial in range(300):
        t = random_tree(rng, rng.randint(3, 7)); S = [x for x in t.leaves if rng.random() < 0.85]
        # Lemma 14.1
        order = rng.sample(S, len(S)); p = {}
        for i, x in enumerate(order):
            p = t.fill([x], p); assert sum(p.values()) == t.u(order[:i + 1]); pre += 1
        q = t.fill(rng.sample(S, len(S)), part=lambda r: rng.randint(0, r)); assert t.within(q)
        r = t.fill(rng.sample(S, len(S)), q); assert sum(r.values()) == t.u(S) and all(r.get(x, 0) >= q.get(x, 0) for x in S)
        assert abs(t.lp({x: 1 for x in S}) - t.u(S)) < 1e-7
        # Phi(w) is the largest value of sum w_x p_x
        w = {x: rng.choice((0, 1, 2, 3, 5)) for x in S}
        byscore = t.fill(sorted(S, key=lambda x: -w[x]))
        assert Phi(t.u, w) == sum(w[x] * byscore.get(x, 0) for x in S) and abs(t.lp(w) - Phi(t.u, w)) < 1e-7
        lv = [x for x in t.leaves if t.u({x}) > 0]
        if len(lv) < 2: continue
        sub = lambda: frozenset(x for x in lv if rng.random() < 0.5) or frozenset([rng.choice(lv)])
        # ---- Theorem 15.1, necessity: requests read from one allocation
        p = t.fill(rng.sample(lv, len(lv)), part=lambda r: rng.randint(0, r))
        mass = lambda E: sum(p.get(x, 0) for x in E)
        reuse = [(E, mass(E) * Fr(rng.randint(0, 4), 4)) for E in (sub() for _ in range(rng.randint(0, 3)))]
        fams = []
        for _ in range(rng.randint(0, 2)):
            sets = [sub() for _ in range(rng.randint(2, 3))]; got = [Fr(0)] * len(sets)
            for x in lv:
                can = [j for j, E in enumerate(sets) if x in E]; left = Fr(p.get(x, 0))
                for j in rng.sample(can, len(can)):
                    give = left * Fr(rng.randint(0, 4), 4); got[j] += give; left -= give
            fams.append([(E, got[j] * Fr(rng.randint(2, 4), 4)) for j, E in enumerate(sets)])
        paths = []
        for _ in range(rng.randint(0, 2)):
            terms = [(E, rng.randint(1, 5)) for E in (sub() for _ in range(rng.randint(1, 3))) if mass(E) > 0]
            if terms: paths.append((terms, float(sum(Fr(qq) / mass(E) for E, qq in terms)) * rng.choice((1.0, 1.3))))
        # display (15.2) for two reusable requests
        E1, E2 = sub(), sub(); assert mass(E1) + mass(E2) <= t.u(E1 | E2) + t.u(E1 & E2)
        for rep in range(4):
            tr = [rng.choice((0, 0.5, 1, 3)) for _ in reuse]; tf = [[rng.choice((0, 0.5, 1, 3)) for _ in fam] for fam in fams]
            bp = [[rng.choice((0, 0.5, 1, 3)) for _ in terms] for terms, _ in paths]
            w = {x: sum(tj for tj, (E, d) in zip(tr, reuse) if x in E)
                    + sum(max([tj for tj, (E, d) in zip(tfam, fam) if x in E], default=0) for tfam, fam in zip(tf, fams))
                    + sum(b for bb, (terms, _) in zip(bp, paths) for b, (E, qq) in zip(bb, terms) if x in E) for x in lv}
            lhs = sum(tj * float(d) for tj, (E, d) in zip(tr, reuse)) + sum(tj * float(d) for tfam, fam in zip(tf, fams) for tj, (E, d) in zip(tfam, fam)) \
                + sum(sum(sqrt(qq * b) for b, (E, qq) in zip(bb, terms)) ** 2 / La for bb, (terms, La) in zip(bp, paths))
            assert lhs <= Phi(t.u, w) * (1 + 1e-9) + 1e-9; nec += 1
        # ---- sufficiency without path bounds: a linear program decides, and its multipliers must violate display (15.1)
        reuse = [(sub(), rng.randint(1, 14)) for _ in range(rng.randint(0, 2))]
        fams = [[(sub(), rng.randint(1, 8)) for _ in range(rng.randint(2, 3))] for _ in range(rng.randint(1, 2))]
        nx = len(lv); ix = {x: i for i, x in enumerate(lv)}; ycol = {}
        for f, fam in enumerate(fams):
            for j, (E, d) in enumerate(fam):
                for x in E: ycol[(f, j, x)] = nx + len(ycol)
        nv = nx + len(ycol) + 1; th = nv - 1; rows, rhs, dem = [], [], []
        def row(): rows.append([0.0] * nv); rhs.append(0.0); return rows[-1]
        for a in range(t.n):
            r = row(); rhs[-1] = float(t.cap[a])
            for x in t.under[a]:
                if x in ix: r[ix[x]] = 1.0
        for E, d in reuse:
            r = row(); r[th] = float(d); dem.append((len(rows) - 1, ('r', E, d)))
            for x in E: r[ix[x]] = -1.0
        for f, fam in enumerate(fams):
            for j, (E, d) in enumerate(fam):
                r = row(); r[th] = float(d); dem.append((len(rows) - 1, ('f', f, j, E, d)))
                for x in E: r[ycol[(f, j, x)]] = -1.0
            for x in lv:
                cols = [ycol[(f, j, x)] for j, (E, d) in enumerate(fam) if x in E]
                if cols:
                    r = row(); r[ix[x]] = -1.0
                    for c in cols: r[c] = 1.0
        obj = [0.0] * nv; obj[th] = -1.0
        res = linprog(obj, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(0, None)] * (nv - 1) + [(0, 2)], method="highs")
        theta = -res.fun
        if theta >= 1 + 1e-7: feasible += 1
        elif theta <= 1 - 1e-6:
            mult = -res.ineqlin.marginals; tr = {}; tf = defaultdict(dict)
            for ri, info in dem:
                if info[0] == 'r': tr[id(info)] = (mult[ri], info[1], info[2])
                else: tf[info[1]][info[2]] = (mult[ri], info[3], info[4])
            w = {x: sum(tj for tj, E, d in tr.values() if x in E)
                    + sum(max([tj for tj, E, d in fam.values() if x in E], default=0) for fam in tf.values()) for x in lv}
            lhs = sum(tj * d for tj, E, d in tr.values()) + sum(tj * d for fam in tf.values() for tj, E, d in fam.values())
            assert abs(lhs - 1) < 1e-6 and lhs > Phi(t.u, w) + 1e-7; cert += 1
        # ---- sufficiency with one path bound: the least path sum, and the prices that prove it is least
        terms = [(sub(), rng.randint(1, 5)) for _ in range(rng.randint(2, 3))]
        M = np.array([[1.0 if x in t.under[a] else 0.0 for x in lv] for a in range(t.n)]); cv = np.array([float(c) for c in t.cap])
        In = np.array([[1.0 if x in E else 0.0 for x in lv] for E, _ in terms]); qv = np.array([float(qq) for _, qq in terms])
        starts = [t.fill([x] + [z for z in lv if z != x]) for x in lv]
        p0 = np.array([sum(s.get(x, 0) for s in starts) / len(starts) for x in lv]) * 0.9
        def f(pp):
            with np.errstate(divide="ignore"): return float(qv @ (1 / (In @ pp)))
        def grad(pp):
            with np.errstate(divide="ignore"): return -(In.T @ (qv / (In @ pp) ** 2))
        res = minimize(f, p0, jac=grad, method="SLSQP", bounds=[(0, None)] * len(lv),
                       constraints=[{'type': 'ineq', 'fun': lambda pp: cv - M @ pp, 'jac': lambda pp: -M}],
                       options={'ftol': 1e-14, 'maxiter': 2000})
        if not res.success:                                     # a second method where the first stops without success
            res = minimize(f, p0, jac=grad, method="trust-constr", bounds=[(1e-12, None)] * len(lv),
                           constraints=[LinearConstraint(M, -np.inf, cv)], options={'gtol': 1e-12, 'xtol': 1e-14, 'maxiter': 5000})
            second += 1
        assert np.all(In @ res.x > 1e-9) and np.all(M @ res.x <= cv + 1e-7) and np.all(res.x >= -1e-12)
        b = qv / (In @ res.x) ** 2
        w = {x: float(sum(b[i] for i, (E, _) in enumerate(terms) if x in E)) for x in lv}
        # necessity gives Phi(w) >= (sum sqrt(q_i b_i))^2 / (least path sum) >= the value found; equality shows that the
        # value found is the least one, and that for any smaller budget these prices violate display (15.1)
        assert abs(Phi(t.u, w) - res.fun) <= 1e-5 * res.fun, (Phi(t.u, w), res.fun); pathok += 1
    for trial in range(400):                                                   # Proposition 15.2 by enumeration
        t = random_tree(rng, rng.randint(2, 5), capmax=3); S = [x for x in t.leaves if t.cap[x] > 0]
        if not S: continue
        cl = defaultdict(list)
        for x in S: cl[rng.randint(0, 2)].append(x)
        cl = list(cl.values()); d = [rng.randint(1, 4) for _ in cl]
        brute = 0
        for mm in itertools.product(*[range(t.cap[x] + 1) for x in S]):
            q = dict(zip(S, mm))
            if t.within(q) and all(sum(q[x] for x in E) in (0,) or sum(q[x] for x in E) >= dj for E, dj in zip(cl, d)):
                brute = max(brute, sum(mm))
        best = 0
        for mask in range(1 << len(cl)):
            I = [j for j in range(len(cl)) if mask >> j & 1]
            if all(sum(d[j] for j in J) <= t.u([x for j in J for x in cl[j]])
                   for r in range(1, len(I) + 1) for J in itertools.combinations(I, r)):
                best = max(best, t.u([x for j in I for x in cl[j]]))
        assert best == brute; classes += 1
    say(f"   Lemma 14.1 on 300 random trees: the greedy total on each of {pre} prefixes equals u of the prefix; a feasible "
        f"allocation is increased to total u(S); u(S) agrees with a linear program")
    say(f"   Section 15.1: Phi(w) equals the largest value of sum w_x p_x (greedy by score, and a linear program)")
    say(f"   Theorem 15.1, necessity: display (15.1) in {nec} cases (requests, families, path bounds and prices at random); "
        f"display (15.2) on each tree")
    say(f"   Theorem 15.1, sufficiency: without path bounds a linear program found a common allocation in {feasible} cases "
        f"and none in {cert}; in each of the {cert} its multipliers violate display (15.1). With one path bound the least "
        f"path sum (numerical minimization, a second method in {second} cases) equals Phi at the prices q_i / y_i^2 in all "
        f"{pathok} cases, so those prices violate display (15.1) for any smaller budget")
    say(f"   Proposition 15.2 on {classes} small integer instances, by listing every integer allocation")

# =========================================================================================================
# Section 13.4: the comparison problem on the complete group
# =========================================================================================================
def candidates(g, elig):
    """Every (x, y, c) with its replacement pairs (a, b) and the groups that can witness each sign (display (13.6))."""
    assert all(g.lab[z][i][1] <= 17 for z in elig for i in range(H) if g.lab[z][i][0] & 1)
    u18 = {z: [2 ** i * 3 ** (17 - g.lab[z][i][1]) if g.lab[z][i][0] & 1 else 0 for i in range(H)] for z in elig}
    ins = set(elig); cand = defaultdict(list)
    for x in elig:
        for y in elig:
            if y == x or (y - x) & 1: continue
            for c in (7, 13):
                for b in elig:
                    if (b - x) & 1: continue
                    a = x + c * (y - b)
                    if a not in ins: continue
                    distinct = len({g.lab[z][5][0] for z in (x, y, a, b)}) == 4
                    assert distinct == (len({g.lab[z][5] for z in (x, y, a, b)}) == 4)       # integers or full labels: the same
                    if not distinct: continue
                    assert (a - x) % 2 == 0 and x + c * y == a + c * b
                    pos, neg = [], []                           # one set of groups for each time of that sign
                    for i in range(5, H):
                        d = u18[x][i] + c * u18[y][i] - u18[a][i] - c * u18[b][i]
                        for sign, triples, where in ((1, ((x, a, 1), (y, b, c)), pos), (-1, ((a, x, 1), (b, y, c)), neg)):
                            if sign * d > 0:
                                where.append({g.path[z][i] for z, w, e in triples
                                              if g.lab[z][i] != g.lab[w][i] and 2 * e * u18[z][i] >= abs(d)})
                    cand[(x, y, c)].append((a, b, pos, neg))
    return cand

def peel(S, cand, mass, k, one=None, mode="some"):
    """Delete every leaf without a mate until nothing changes. mass(S) gives a number per group, or None (no sign test).
    mode "some": for each sign, some time of that sign has a witness of mass at least k (the reading that gives the
    paper's table); "every": every time of that sign has one; "separate": the two signs may use different pairs (a, b)."""
    S = set(S); hist = []
    while True:
        m = mass(S) if mass else None
        def side(times):
            hit = [any(m[n] >= k for n in nodes) for nodes in times]
            return bool(hit) and (all(hit) if mode == "every" else any(hit))
        def good(x, y):
            for c in (7, 13):
                cs = [(pos, neg) for a, b, pos, neg in cand.get((x, y, c), ()) if a in S and b in S]
                if m is None: ok = bool(cs)
                elif mode == "separate": ok = any(side(pos) for pos, neg in cs) and any(side(neg) for pos, neg in cs)
                else: ok = any(side(pos) and side(neg) for pos, neg in cs)
                if not ok: return False
            return True
        mates = [(x, y) for x in sorted(S) for y in sorted(S) if y != x and not (y - x) & 1 and good(x, y)]
        hist.append((len(S), len(mates))); keep = {x for x, _ in mates}
        if keep == S: return S, mates, hist
        S = S - {one.choice(sorted(S - keep))} if one else keep

def sec13_example(g, elig):
    say("== Section 13.4")
    cand = candidates(g, elig)
    local = lambda S: g.Unodes(S)
    cont = lambda S: [min(a, b) for a, b in zip(g.Unodes(S), g.anc)]
    table = [("replacements only", None, 0, 46, 197, 7413), ("local", local, 600, 43, 114, 7220), ("local", local, 680, 43, 107, 7220),
             ("local", local, 681, 0, 0, 0), ("with containing groups", cont, 427, 43, 99, 7220), ("with containing groups", cont, 428, 0, 0, 0)]
    out = {}
    for name, mass, k, n, mt, ub in table:
        S, mates, hist = peel(elig, cand, mass, k); out[(name, k)] = (S, mates)
        assert (len(S), len(mates), g.u(S)) == (n, mt, ub), (name, k, len(S), len(mates), g.u(S))
    say(f"   {sum(len(v) for v in cand.values())} replacement pairs for {len(cand)} triples (x, y, c) among the 64 leaves")
    say("   the table of Proposition 13.4, six lines (leaves, ordered mates, root bound): (46, 197, 7413), (43, 114, 7220), "
        "(43, 107, 7220), (0, 0, 0), (43, 99, 7220), (0, 0, 0): as stated")
    # thresholds on a grid, and deletion of one failing leaf at a time (Lemma 13.3)
    grid = (1, 100, 200, 300, 400, 426, 427, 428, 429, 500, 600, 679, 680, 681, 682, 800, 2000)
    sizes = {nm: [len(peel(elig, cand, ms, k)[0]) for k in grid] for nm, ms in (("local", local), ("containing", cont))}
    assert all((s > 0) == (k <= 680) for s, k in zip(sizes["local"], grid)) and all((s > 0) == (k <= 427) for s, k in zip(sizes["containing"], grid))
    assert all(a >= b for nm in sizes for a, b in zip(sizes[nm], sizes[nm][1:]))
    rng = random.Random(3); singles = 0
    for name, mass, k in (("local", local, 680), ("local", local, 681), ("with containing groups", cont, 427), ("with containing groups", cont, 428), ("replacements only", None, 0)):
        for rep in range(3):
            assert peel(elig, cand, mass, k, one=rng)[0] == out[(name, k)][0]; singles += 1
    assert all(pos and neg for v in cand.values() for a, b, pos, neg in v)       # every replacement pair has both signs
    for mass, k in ((local, 600), (local, 680), (local, 681), (cont, 427), (cont, 428)):
        sep = peel(elig, cand, mass, k, mode="separate")
        assert (sep[0], len(sep[1])) == (out[(("local" if mass is local else "with containing groups"), k)][0],
                                         len(out[(("local" if mass is local else "with containing groups"), k)][1]))
        assert not peel(elig, cand, mass, k, mode="every")[0]
    say("   readings: the table is the one where, for each sign, some time of that sign has a witness; comparing the states at "
        "time 5 as integers or as full labels changes nothing; every replacement pair has times of both signs; allowing "
        "different replacement pairs for the two signs changes none of the five lines; asking for a witness at every time "
        "of each sign leaves no leaf at any of the five thresholds")
    say(f"   on a grid of {len(grid)} thresholds the local test keeps a nonempty set exactly for k <= 680 and the test with "
        f"containing groups exactly for k <= 427; deleting one failing leaf at a time (random choice, {singles} runs) ends at the same sets")
    # the shorter upper bound at 428
    G = g.node(35, (25, 15)); assert (len(g.mem[G]), g.fav[G], g.raw[G]) == (53, 19, 427) and 625 * 19 - 216 * 53 == 427
    under = [g.key[a][0] <= 35 and g.path[g.mem[a][0]][35] == G for a in range(g.n)]
    short = [0 if under[a] else g.raw[a] for a in range(g.n)]
    S, mates, hist = peel(elig, cand, lambda S: short, 428)
    assert not S and hist[:-1] == [(64, 155), (44, 91), (38, 44), (24, 6), (6, 0)]
    say("   the group (25, 15) at time 35: 53 members, 19 favorable, capacity 427; with it and its descendants barred and raw "
        "capacity at least 428 elsewhere the counts are (64, 155), (44, 91), (38, 44), (24, 6), (6, 0), then empty: as stated")
    # the allocation at 427
    S43, mates43 = out[("with containing groups", 427)]; V = cont(S43)
    low = [427 if V[a] >= 427 else 0 for a in range(g.n)]
    for x in S43: low[g.path[x][0]] = max(low[g.path[x][0]], 1)
    L, U = g.LU(low, S43); assert all(l <= u_ for l, u_ in zip(L, U)) and (L[g.root], U[g.root]) == (3437, 7220)
    p = g.allocate(L, U, 7220); m = g.masses(p)
    assert g.within(p) and sum(p.values()) == 7220 and set(p) == S43 and all(isinstance(v, int) and v >= 1 for v in p.values())
    assert all(m[a] >= 427 for a in range(g.n) if V[a] >= 427)
    S2, mates2, _ = peel(S43, cand, lambda S: m, 427); assert S2 == S43 and mates2 == mates43 and len(mates2) == 99
    plow = g.allocate(L, U, 3437); assert g.within(plow) and peel(S43, cand, lambda S: g.masses(plow), 427)[1] == mates43
    say(f"   lower bounds one on the 43 leaves and 427 on the {sum(1 for a in range(g.n) if V[a] >= 427)} groups with V >= 427: "
        f"L <= U everywhere, root interval [3437, 7220]; an integer allocation of total 7220 built from the intervals stays "
        f"inside every original capacity and, with its true masses in display (13.6), keeps all 43 leaves and the same 99 ordered mates")
    return cand

# =========================================================================================================
# Section 14 on the complete group
# =========================================================================================================
def split_weight(g, k, S, A):
    """K_k(S, A) of Section 14.4."""
    S = frozenset(S); A = set(A); lo = g.classes(k, S); hi = g.classes(k + 1, S); tot = Fr(0)
    for i in range(H):
        for (a, r), E in lo[i].items():
            if (a, r) in hi[i] and (a, r + (1 << k)) in hi[i] and E & A: tot += Fr(2 ** i, 3 ** g.key[a][1][1])
    return tot

def sec14_group(g, elig, S0):
    say("== Section 14 on the complete group")
    P = g.P; rng = random.Random(14)
    # display (14.4) and the remark on odd steps
    for x in P:
        run = Fr(0); odd = Fr(0)
        for j in range(1, H + 1):
            run += g.Q[x][j - 1]; odd += g.Q[x][j - 1] if g.lab[x][j - 1][0] & 1 else 0
            A = g.Q[x][j] * g.lab[x][j][0] - x
            assert run == g.Q[x][j] - 1 + 4 * A and odd == 3 * A
    # first meetings: A_h(x) >= y - x
    meets = 0
    for ix, x in enumerate(P):
        for y in P[ix + 1:]:
            lo, hi = 0, H                                        # equal labels persist, so bisect
            while lo < hi:
                mid = (lo + hi) // 2
                if g.path[x][mid] == g.path[y][mid]: hi = mid
                else: lo = mid + 1
            assert g.Q[x][lo] * g.lab[x][lo][0] - x >= y - x; meets += 1
    say(f"   display (14.4) at every member and time; three times the correction is the sum over the odd steps; "
        f"A_h(x) >= y - x at the first meeting of each of the {meets} pairs x < y")
    # Lemma 14.1 on the group
    pre = 0
    for rep in range(6):
        A = rng.sample(elig, rng.randint(5, 64)); p = {}
        for i, x in enumerate(A): p = g.fill([x], p); assert sum(p.values()) == g.u(A[:i + 1]); pre += 1
        q = rand_alloc(g, rng, A, full=0.2); r = g.fill(rng.sample(A, len(A)), q)
        assert g.within(q) and g.within(r) and sum(r.values()) == g.u(A)
    say(f"   Lemma 14.1 on the group: {pre} prefixes of random orders have total u(prefix); random allocations are increased to u(S)")
    # Theorem 14.2
    exact = forced = capped = 0
    for S in (frozenset(S0), frozenset(elig)):
        for x in sorted(S0):
            for k in (0, 1, 2, 3):
                sets = g.Esets(x, k, S); us = [g.u(E) for E in sets]; Qx = g.Q[x]
                assert all(sets[i] <= sets[i + 1] for i in range(H - 1)) and x in sets[0]
                order, seen = [], set()
                for E in sets: order += sorted(E - seen); seen |= E
                p = g.fill(order); assert [sum(p.get(y, 0) for y in E) for E in sets] == us
                ell = g.ell(x, k, S); assert g.calH(x, k, p) == ell == sum(Qx[i] / us[i] for i in range(H)); exact += 1
                if S != frozenset(S0) or k not in (1, 2): continue
                for L in (ell * Fr(9, 8), ell + 3, ell):
                    den = [L - sum(Qx[i] / us[i] for i in range(a)) for a in range(H)]; assert all(dd > 0 for dd in den)
                    bstar = max(sum(Qx[a:H]) / den[a] for a in range(H))          # display (14.3) at j = h - 1
                    cut = lambda b: sum(Qx[i] / min(us[i], b) for i in range(H))  # display (14.2)
                    assert bstar <= us[-1] and cut(bstar) <= L and cut(bstar * Fr(999999, 1000000)) > L
                    bi = -(-bstar.numerator // bstar.denominator)
                    pc = g.fill(order, extra=[(sets[-1], bi)])
                    assert [sum(pc.get(y, 0) for y in E) for E in sets] == [min(c, bi) for c in us]
                    assert g.calH(x, k, pc) == cut(bi) <= L and (bi == 1 or cut(bi - 1) > L); capped += 1
                    bf = bstar * Fr(rng.randint(2, 9), 10) + 1
                    pf = g.fill(order, extra=[(sets[-1], bf)])
                    assert [sum(pf.get(y, 0) for y in E) for E in sets] == [min(c, bf) for c in us]
    S = frozenset(elig); parts = sibling = 0
    for rep in range(25):
        p = rand_alloc(g, rng, rng.sample(elig, rng.randint(20, 64)), full=rng.choice((0.2, 0.7)))
        for x in rng.sample(sorted(p), min(4, len(p))):
            for k in (1, 2):
                sets = g.Esets(x, k, S); us = [g.u(E) for E in sets]; Qx = g.Q[x]
                s = [sum(p.get(y, 0) for y in E) for E in sets]; Hk = g.calH(x, k, p)
                assert Hk == sum(Qx[i] / s[i] for i in range(H)) and all(a <= b for a, b in zip(s, us))
                pre_u = [Fr(0)]; pre_q = [Fr(0)]
                for i in range(H): pre_u.append(pre_u[-1] + Qx[i] / us[i]); pre_q.append(pre_q[-1] + Qx[i])
                for j in range(H):                                                # display (14.3) with L = the path sum
                    for a in range(j + 1):
                        den = Hk - pre_u[a] - (pre_u[H] - pre_u[j + 1]); assert den > 0
                        assert s[j] >= (pre_q[j + 1] - pre_q[a]) / den; forced += 1
                W = [pre_q[j] for j in range(H + 1)]                              # summation by parts
                terms = [W[j] * (Fr(1, s[j - 1]) - Fr(1, s[j])) for j in range(1, H)]
                assert Hk == W[H] / s[H - 1] + sum(terms) and all(tm >= 0 for tm in terms); parts += 1
                up = g.Esets(x, k + 1, S); uu = [g.u(E) for E in up]              # display (14.5)
                for j in range(H):
                    pD = sum(p.get(y, 0) for y in sets[j] - up[j])
                    assert all(sets[i] - up[i] <= sets[j] - up[j] for i in range(j))
                    lhs = sum(Qx[i] / min(us[i], uu[i] + pD) for i in range(j + 1)) + sum(Qx[i] / us[i] for i in range(j + 1, H))
                    assert lhs <= Hk; sibling += 1
    say(f"   Theorem 14.2: the order of first appearance attains every u_i^k at once, so the least path sum is l_k "
        f"({exact} cases (x, k, S)); display (14.2) and the least mass of display (14.3) at j = h - 1, with its integer "
        f"rounding, are exact ({capped} cases); display (14.3) holds at all {forced} triples (path, a, j) of random allocations")
    say(f"   Section 14.2: summation by parts with nonnegative terms ({parts} paths); display (14.5) at {sibling} pairs (path, j)")
    # Theorem 14.3
    ident = barrier = 0
    for rep in range(12):
        p = rand_alloc(g, rng, rng.sample(elig, rng.randint(15, 64)), full=rng.choice((0.3, 1.0))); Sp = frozenset(p)
        for k in (0, 1, 2, 3):
            assert sum(p[x] * (g.calH(x, k + 1, p) - g.calH(x, k, p)) for x in p) == split_weight(g, k, Sp, Sp); ident += 1
    for S in (frozenset(S0), frozenset(elig)):
        for k in (0, 1, 2):
            lk = {x: g.ell(x, k, S) for x in S}; lk1 = {x: g.ell(x, k + 1, S) for x in S}; Lk = max(lk.values())
            for rep in range(15):
                p = rand_alloc(g, rng, S, full=rng.choice((0.3, 1.0))); A = {x for x in S if rng.random() < rng.choice((0.3, 1.0))}
                KA = split_weight(g, k, S, A)
                assert sum(p.get(x, 0) * (lk1[x] - lk[x]) for x in A) <= KA
                assert sum(p.get(x, 0) * max(lk1[x] - Lk, 0) for x in A) <= KA; barrier += 1
    say(f"   Theorem 14.3: display (14.6) exactly for {ident} pairs (allocation, k); display (14.7), and the stronger form "
        f"with l_k in place of L_k that its proof gives, in {barrier} cases")
    # Proposition 13.2 with the coefficients 2^i / 3^j on a full allocation
    p = g.fill(sorted(elig)); m = g.masses(p); Sp = set(p); V = [min(a, b) for a, b in zip(g.Unodes(elig), g.anc)]
    aF = [Fr(2 ** g.key[a][0], 3 ** g.key[a][1][1]) if g.key[a][0] < H else Fr(0) for a in range(g.n)]
    B = max(sum(aF[a] / m[a] for a in g.path[x]) for x in Sp); assert B == max(g.calH(x, 0, p) for x in Sp)
    occupied = sorted({a for x in Sp for a in g.path[x]}); below = defaultdict(Fr)
    for a in occupied:
        for b in g.path[g.mem[a][0]][g.key[a][0]:]: below[b] += aF[a]
    for F in occupied:
        above = g.path[g.mem[F][0]][g.key[F][0] + 1:]
        assert below[F] <= V[F] * (B - sum(aF[A] / V[A] for A in above))
    say(f"   Proposition 13.2 with a_F = 2^i / 3^j on the allocation filled in increasing order: display (13.5) at {len(occupied)} groups")

# =========================================================================================================
# Section 16
# =========================================================================================================
def sec16_crossing(g, elig):
    say("== Section 16.1")
    def cross(z, b=62000):
        for i in range(H):
            if g.Q[z][i] * g.lab[z][i][0] < b <= g.Q[z][i + 1] * g.lab[z][i + 1][0]: return i
    rows = defaultdict(list); whole = defaultdict(list)
    for z in g.P: whole[None if cross(z) is None else g.key[g.path[z][cross(z)]]].append(z)
    for z in elig: rows[g.key[g.path[z][cross(z)]]].append(z)
    r38, r40 = (38, (29, 17)), (40, (7, 17))
    assert sorted(rows) == [r38, r40] and sorted(k for k in whole if k) == [r38, r40] and all(z >= 62000 for z in whole[None])
    for key in (r38, r40):                                      # all members of the group cross together
        assert sorted(whole[key]) == sorted(g.mem[g.id[key]])
    cl = {(key, r): frozenset(z for z in rows[key] if z % 4 == r) for key in (r38, r40) for r in range(4)}
    got = {key: [g.u(cl[(key, r)]) for r in range(4)] + [g.u(cl[(key, 1)] | cl[(key, 3)])] for key in (r38, r40)}
    assert got[r38] == [0, 2089, 1262, 3592, 4556] and got[r40] == [170, 1709, 1075, 1883, 3261]
    idx = [j for j in sorted(cl) if cl[j]]; E = lambda I: frozenset().union(*(cl[j] for j in I))
    profile = []                                                # for every set I of classes: its value and the largest d it admits
    for mask in range(1, 1 << len(idx)):
        I = [idx[q] for q in range(len(idx)) if mask >> q & 1]
        dmax = min(g.u(E(J)) // len(J) for r in range(1, len(I) + 1) for J in itertools.combinations(I, r))
        profile.append((dmax, g.u(E(I)), I))
    best = lambda d: max([v for dm, v, I in profile if dm >= d] + [0])     # display (15.3)
    odd = [(r38, 1), (r38, 3), (r40, 1), (r40, 3)]
    assert best(1630) == 7817 == g.u(E(odd)) and best(1631) == 6439 == 4556 + 1883 and 2 * 1631 == 3262 > 3261
    keep = lambda d: [j for j in idx if g.u(cl[j]) >= d]
    assert keep(1630) == keep(1631) == sorted(odd)
    steps = []; d = 1
    while best(d) > 0:
        v = best(d); hi = max(dm for dm, val, I in profile if val >= v); steps.append((d, hi, v)); d = hi + 1
    # the explicit allocations
    row1 = sorted(z for z in rows[r38] if z & 1); c1 = sorted(cl[(r40, 1)]); c3 = sorted(cl[(r40, 3)])
    tot = lambda p, j: sum(p.get(z, 0) for z in cl[j])
    p = g.fill(row1 + c1 + c3); assert g.within(p) and [tot(p, j) for j in odd] == [1914, 2642, 1709, 1552]
    p2 = dict(p); p2[58913] -= 79; p2[58919] = p2.get(58919, 0) + 79
    assert p[58913] >= 79 and g.within(p2) and [tot(p2, j) for j in odd] == [1914, 2642, 1630, 1631] and sum(p2.values()) == 7817
    p3 = g.fill(row1 + c3); assert g.within(p3) and [tot(p3, j) for j in odd] == [1914, 2642, 0, 1883] and sum(p3.values()) == 6439
    own = lambda p, z: sum(w for y, w in p.items() if y % 4 == z % 4 and g.path[y][cross(z)] == g.path[z][cross(z)])
    assert all(own(p2, z) >= 1630 for z in p2 if p2[z] > 0) and all(own(p3, z) >= 1631 for z in p3 if p3[z] > 0)
    say(f"   the first crossing of 62000 happens from two groups, (29, 17) at time 38 and (7, 17) at time 40, for the 64 leaves "
        f"(38 and 26) and for the whole group (364 and 254; the other {len(whole[None])} members start at 62000 or above)")
    say("   the table: 0, 2089, 1262, 3592, 4556 and 170, 1709, 1075, 1883, 3261: as stated")
    say("   display (15.3) over all sets of classes: 7817 at d = 1630 and 6439 at d = 1631; the fills give 1914, 2642, 1709, 1552; "
        "moving 79 units from 58913 to 58919 stays inside every capacity and gives 1630, 1631; class 3 alone gives 1883: as stated")
    say(f"   beyond the text, the exact maximum as a function of d (from d, to d, maximum): {steps}")

def sec16_budgets(g, elig):
    say("== Section 16.2")
    S = frozenset(elig); rng = random.Random(16)
    order_by = lambda A, bud: sorted(A, key=lambda z: (-max(g.ell(z, k, A) / L for k, L in bud.items()), z))
    def witness(order, bud, total):
        p = g.fill(order); w = g.worst(p, bud)
        assert g.within(p) and sum(p.values()) == total and all(isinstance(v, int) for v in p.values()), sum(p.values())
        assert all(w[k] <= bud[k] for k in bud), {k: float(v) for k, v in w.items()}
        return p, w
    D1, s1 = g.survivors(S, {1: 22}); S0, s2 = g.survivors(S, {2: 24}); S0b, s3 = g.survivors(S, {1: 22, 2: 24})
    D4, s4 = g.survivors(S, {1: 14}); D5, s5 = g.survivors(S, {2: 27}); D6, s6 = g.survivors(S, {1: 14, 2: 27})
    hi = Fr(271, 10)
    assert g.survivors(S, {2: hi})[0] == D5 and g.survivors(S, {1: 14, 2: hi})[0] == D6
    assert [(len(D), g.u(D)) for D in (D1, S0, S0b, D4, D5, D6)] == [(47, 7817), (34, 7138), (34, 7138), (30, 7145), (39, 7138), (16, 4154)]
    assert s2 == [64, 44, 37, 35, 34] and s3 == [64, 43, 35, 34] and S0 == S0b
    assert 270 ** 20 <= 2 ** 19 * 140 ** 20 <= 271 ** 20                      # 27 <= 14 * 2^0.95 <= 27.1
    say(f"   individual tests: |D(S)| and u(D(S)) are (47, 7817), (34, 7138), (34, 7138), (30, 7145), (39, 7138), (16, 4154); "
        f"sizes 64, 44, 37, 35, 34 and 64, 43, 35, 34 with the same final set; the same sets at 27 and 27.1; "
        f"27 <= 14 x 2^0.95 <= 27.1: as stated")
    # one failing leaf at a time gives the same set (Section 15.3)
    for bud, D in (({2: 24}, S0), ({1: 14, 2: 27}, D6)):
        for rep in range(2):
            A = S
            while True:
                bad = sorted(x for x in A if any(g.ell(x, k, A) > L for k, L in bud.items()))
                if not bad: break
                A = A - {rng.choice(bad)}
            assert A == D
    # the extra step
    x, y = 58913, 58919
    ex = g.Esets(x, 2, S0); ey = g.Esets(y, 2, S0)
    assert [g.u(E) for E in ex] == [280] * 35 + [1153] * 2 + [1709] * 4 and all(E == {x} for E in ex[:35]) and ex[35] != {x}
    assert [g.u(E) for E in ey] == [280] * 33 + [450] * 4 + [1199] * 4 and all(E == {y} for E in ey[:33])
    assert all(E == {58919, 59051} for E in ey[33:37])
    Qs = lambda z, a, b: sum(g.Q[z][a:b])
    def lows(L2):
        bx = Qs(x, 0, 35) / (L2 - Qs(x, 35, 37) / 1153 - Qs(x, 37, 41) / 1709)
        by = Qs(y, 33, 37) / (L2 - Qs(y, 0, 33) / 280 - Qs(y, 37, 41) / 1199)
        return bx, by
    bx, by = lows(24); ceil = lambda v: -(-v.numerator // v.denominator)
    assert (ceil(bx), ceil(by)) == (113, 381) and 113 + 381 == 494 == 450 + 44
    n33 = g.node(33, (296, 16))
    assert all(g.path[z][33] == n33 for z in (58913, 58919, 59051)) and g.cap[n33] == 450 and g.u({58913, 58919, 59051}) <= 450
    say(f"   the two-bit sets of 58913 and 58919 on S_0 and their capacities 280, 1153, 1709 and 280, 450, 1199; lower bounds "
        f"{float(bx):.3f} and {float(by):.3f}, so 113 and 381 units; all three integers in the group (296, 16) at time 33 "
        f"of capacity 450 ({len(g.mem[n33])} members, {g.fav[n33]} favorable): as stated")
    alt = {}
    for om in (x, y):
        assert g.u(S0 - {om}) == 7138
        for name, bud in (("two", {2: 24}), ("both", {1: 22, 2: 24})): alt[(om, name)] = g.survivors(S0 - {om}, bud)[0]
    assert [g.u(alt[kk]) for kk in ((x, "two"), (x, "both"), (y, "two"), (y, "both"))] == [5755, 4556, 6265, 4556]
    say("   omitting 58913 or 58919 leaves u = 7138 before recalculation; after it 5755, 4556 and 6265, 4556: as stated")
    # the witnesses
    w = {}
    w[1] = witness(sorted(D1, key=lambda z: (z % 14, z)), {1: 22}, 7817)
    w[2] = witness(order_by(alt[(y, "two")], {2: 24}), {2: 24}, 6265)
    w[3] = witness(order_by(alt[(y, "both")], {1: 22, 2: 24}), {1: 22, 2: 24}, 4556)
    w[4] = witness(order_by(D4, {1: 14}), {1: 14}, 7145)
    w[5] = witness(sorted(D5, key=lambda z: (z % 7, z)), {2: 27}, 7138)
    w[6] = witness(order_by(D6, {1: 14, 2: 27}), {1: 14, 2: 27}, 4154)
    say("   the six witnesses, each filled in the stated order, recounted against every original capacity, with the path sums "
        "recomputed from the positive masses: totals 7817, 6265, 4556, 7145, 7138, 4154 with all required bounds satisfied. "
        "Largest path sums: " + "; ".join(f"row {r}: " + ", ".join(f"k = {k}: {float(v):.4f}" for k, v in w[r][1].items()) for r in w))
    other = {}                                                  # other orders in the two rows where the proof names one
    for r, D, bud in ((1, D1, {1: 22}), (5, D5, {2: 27})):
        for name, order in (("default", order_by(D, bud)), ("increasing", sorted(D))):
            p = g.fill(order); k = next(iter(bud)); other[(r, name)] = (sum(p.values()), g.worst(p, bud)[k], bud[k])
    assert all(wv > b for tot, wv, b in other.values()) and [v[0] for v in other.values()] == [7817, 7817, 7138, 7138]
    say("   beyond the text, other orders in rows 1 and 5 (total, largest path sum, budget): " + "; ".join(
        f"row {r}, {name} order: {tot}, {float(wv):.4f}, {b}" for (r, name), (tot, wv, b) in other.items()))
    # an attempt to beat the two maxima that rest on the case split
    found = {}
    for r, bud, top in ((2, {2: 24}, 6265), (3, {1: 22, 2: 24}, 4556)):
        best = 0; tries = 0
        for rep in range(20):
            A = frozenset(z for z in elig if rng.random() < rng.choice((0.7, 0.9, 1.0)))
            for _ in range(12):
                A = g.survivors(A, bud)[0]
                if not A: break
                p = g.fill(order_by(A, bud) if rng.random() < 0.7 else rng.sample(sorted(A), len(A)))
                bad = {z: max(g.calH(z, k, p) / L for k, L in bud.items()) for z in p}
                worstz = max(bad, key=bad.get)
                if bad[worstz] <= 1:
                    assert g.within(p) and sum(p.values()) <= top; best = max(best, sum(p.values())); tries += 1; break
                A = A - {worstz}
        found[r] = (best, tries)
    say(f"   an attempt to beat rows 2 and 3 (random sets, deletion of the worst path until the bounds hold): best totals "
        f"{found[2][0]} and {found[3][0]} over {found[2][1]} and {found[3][1]} feasible allocations, none above 6265 and 4556")
    # the integer 57485
    z = 57485; l1 = g.ell(z, 1, S0); l2 = g.ell(z, 2, S0)
    assert Fr(19720, 1000) < l1 < Fr(19721, 1000) and Fr(23145, 1000) < l2 < Fr(23146, 1000)
    e1 = g.Esets(z, 1, S0); e2 = g.Esets(z, 2, S0); D40 = e1[40] - e2[40]
    assert sorted(D40) == [58919, 59051, 59351, 59435, 59531]
    lhs = lambda mass: sum(g.Q[z][i] / min(g.u(e1[i]), g.u(e2[i]) + mass) for i in range(H))
    assert lhs(177) > Fr(22001, 1000) and lhs(178) < Fr(21998, 1000) and lhs(0) > 22
    A2 = alt[(y, "two")]; assert not (A2 & D40) and z in A2 and g.ell(z, 1, A2) > Fr(23145, 1000) and z not in alt[(y, "both")]
    assert g.ell(z, 1, A2) == g.ell(z, 2, A2)
    L, U = g.LU([1 if a < g.nl else 0 for a in range(g.n)], S0)
    assert all(l <= u_ for l, u_ in zip(L, U)) and (L[g.root], U[g.root]) == (34, 7138) and 7138 - 4556 == 2582 and 6265 - 4556 == 1709
    say(f"   57485 on S_0: one-bit minimum {float(l1):.5f}, two-bit minimum {float(l2):.5f}; display (14.5) at j = 40 needs 178 "
        f"units from the five integers named (left side {float(lhs(177)):.5f} at 177, {float(lhs(178)):.5f} at 178); after "
        f"58919 is excluded and the two-bit test repeated all five are gone and its one-bit minimum is "
        f"{float(g.ell(z, 1, A2)):.5f}; root interval [34, 7138] with one unit on each leaf of S_0: as stated")
    return S0, alt, lows, order_by

def sec16_jump(g, elig, S0, lows, order_by):
    say("== Section 16.4")
    S = frozenset(elig); top = {1: Fr(2222, 100), 2: Fr(2424, 100)}; x, y = 58913, 58919
    assert g.survivors(S, top)[0] == S0 == g.survivors(S, {2: top[2]})[0]
    bx, by = lows(top[2]); assert bx > 110 and by > 369 and bx + by > 450
    alt = {(om, nm): g.survivors(S0 - {om}, bud)[0] for om in (x, y) for nm, bud in (("two", {2: top[2]}), ("both", top))}
    assert [g.u(alt[kk]) for kk in ((x, "two"), (x, "both"), (y, "two"), (y, "both"))] == [5755, 4556, 6265, 6164]
    D = alt[(y, "both")]; assert len(D) == 28
    z = 57545; sets = g.Esets(z, 1, D); us = [g.u(E) for E in sets]; runs = []
    for i in range(H):
        if not runs or sets[i] != sets[runs[-1][0]]: runs.append([i, Fr(0)])
        runs[-1][1] += g.Q[z][i]
    assert [us[i] for i, _ in runs] == [409, 579, 772, 1052, 1608]
    assert [q for _, q in runs] == [Fr(164833, 243), Fr(524288, 2187), Fr(9510584320, 1594323), Fr(34359738368, 14348907), Fr(687194767360, 43046721)]
    a0 = Fr(3952453366989886117, 3951802023409832922)
    assert g.ell(z, 1, D) == sum(q / us[i] for i, q in runs) == 22 * a0 and Fr(10001648219, 10 ** 10) < a0 < Fr(10001648220, 10 ** 10)
    g.survivors(D - {z}, top); assert [g.u(A) for A in g.trace] == [5755, 5392, 4556]
    order = sorted(D, key=lambda v: (-max(g.ell(v, 1, D) / 22, g.ell(v, 2, D) / 24), v))
    p = g.fill(order); w = g.worst(p, {1: 0, 2: 0})
    assert g.within(p) and sum(p.values()) == 6164 and all(isinstance(v, int) for v in p.values()) and w[1] == w[2] == 22 * a0 < 24
    say(f"   at budgets 22.22 and 24.24: the same 34 leaves with or without the one-bit test; lower bounds {float(bx):.3f} and "
        f"{float(by):.3f} (above 110 and 369, sum above 450); the table 5755, 4556, 6265, 6164; the 28 leaves D; for 57545 "
        f"the capacities 409, 579, 772, 1052, 1608, the five sums of Q_i and l_1 = 22 alpha_0 with alpha_0 = "
        f"{float(a0):.10f}; after its removal 5755, 5392, 4556; the witness of total 6164 with largest path sums "
        f"22 alpha_0 at both bit lengths: as stated")
    assert 6265 - 6164 == 101 and 6265 - 4556 == 1709

def sec16_coverage():
    say("== Sections 16.3, 16.6 and 16.7")
    rng = random.Random(166); PhiF = lambda r: r * (2 - r); cases = 0
    for trial in range(500):
        labels = [[(u_, rng.choice((u_, u_, rng.randint(0, u_)))) for u_ in (rng.randint(1, 30) for _ in range(rng.randint(1, 4)))]
                  for _ in range(rng.randint(1, 6))]
        U = [sum(a for a, b in lab) for lab in labels]; V = [sum(b for a, b in lab) for lab in labels]; S = sum(u_ * u_ for u_ in U)
        G0 = 1 - Fr(sum(v * v for v in V), S); d = [1 - Fr(v, u_) for u_, v in zip(U, V)]
        F = lambda r: Fr(sum(u_ * u_ for u_, di in zip(U, d) if di >= r), S)
        Fp = lambda r: Fr(sum(u_ * a for u_, lab in zip(U, labels) for a, b in lab if 1 - Fr(b, a) >= r), S)
        pts = sorted({di for di in d if di > 0})
        assert G0 == sum(F(r) * (PhiF(r) - PhiF(prev)) for prev, r in zip([0] + pts, pts))             # the integral in (16.4)
        EP = sum(Fr(u_ * a, S) * PhiF(1 - Fr(b, a)) for u_, lab in zip(U, labels) for a, b in lab)
        var = sum(Fr(u_ * a, S) * (1 - Fr(b, a) - di) ** 2 for u_, lab, di in zip(U, labels, d) for a, b in lab)
        assert G0 == EP + var == sum(Fr(u_ * u_, S) * PhiF(di) for u_, di in zip(U, d))
        grid = pts + sorted({1 - Fr(b, a) for lab in labels for a, b in lab if b < a}) + [Fr(rng.randint(1, 20), 20) for _ in range(4)]
        assert all(G0 >= PhiF(a) * max(F(a), Fp(a)) for a in grid)
        J = max([PhiF(a) * F(a) for a in pts] + [0])
        assert J == max([PhiF(a) * F(a) for a in grid] + [0]) and J <= G0 and (float(G0) <= float(J) * (1 - log(float(J))) + 1e-12 if J else G0 == 0)
        if G0 > 0:                                                                                      # the converse
            a = G0 / 4; assert min(F(a), Fp(a)) >= a / (1 - a) and sum(Fr(u_ * u_, S) * di for u_, di in zip(U, d)) >= G0 / 2
        W = [rng.randint(0, v) for v in V]; b2 = sum((u_ - w) ** 2 for u_, w in zip(U, W)); h = sqrt(b2 / S)   # Proposition 16.7
        assert float(G0) <= PhiF(min(h, 1)) + 1e-12
        for a in grid:
            assert F(a) * a * a * S <= b2 and float(Fp(a)) <= h / float(a) + 1e-12
            assert sum(u_ * u_ for u_, w in zip(U, W) if w <= (1 - a) * u_) * a * a <= b2
        Xi = rng.randint(0, 40); Dl = [u_ - v for u_, v in zip(U, V)]                                    # display (16.1)
        assert (sum(v * v for v in V) <= Xi * Xi) == (sum(dl * (2 * u_ - dl) for dl, u_ in zip(Dl, U)) >= S - Xi * Xi); cases += 1
    a = Fr(1709, 6265)
    for n in range(1, 8):                                                                               # the two sequences
        assert 1 - Fr(4556 ** 2 + (6265 * n) ** 2, 6265 ** 2 * (1 + n * n)) == PhiF(a) / (1 + n * n)
        assert 1 - Fr(n * 4556 ** 2, n * 6265 ** 2) == PhiF(a)
    for aa in (Fr(1, 3), Fr(3, 4)):                                                                     # sharpness
        for n0, n1 in ((1, 1), (3, 2)):
            G0 = 1 - Fr(n0 + n1 * (1 - aa) ** 2, n0 + n1); assert G0 == PhiF(aa) * Fr(n1, n0 + n1)
    T0 = Fr(30472, 10 ** 8); B = Fr(5, 10 ** 4)
    assert Fr(4711588, 10 ** 7) < PhiF(a) < Fr(4711589, 10 ** 7) and 1 - T0 / B == Fr(39056, 10 ** 5)
    pmin = (1 - T0 / B) / PhiF(a); assert pmin == Fr(3832391969, 4623272250) and Fr(8289349, 10 ** 7) < pmin < Fr(8289350, 10 ** 7)
    assert PhiF(Fr(101, 6265)) < Fr(32, 1000) < 1 - T0 / B
    for trial in range(200):                                                                            # displays (16.5), (16.6)
        aa = rng.uniform(0.05, 1); Bf = rng.uniform(1e-4, 1e-2); E = rng.uniform(0, sqrt(float(T0)))
        pm = max(0.0, 1 - (sqrt(float(T0)) - E) ** 2 / Bf) / (aa * (2 - aa))
        if 0 < pm <= 1: assert abs(E + sqrt(Bf * (1 - pm * PhiF(aa))) - sqrt(float(T0))) < 1e-12
        for pp in (rng.uniform(0, 1), min(1.0, pm + 1e-9)):
            assert (E + sqrt(max(0.0, Bf * (1 - pp * PhiF(aa)))) <= sqrt(float(T0)) + 1e-12) == (pp >= pm - 1e-9) or abs(pp - pm) < 1e-6
    assert Fr(147, 10 ** 6) * 2 == Fr(294, 10 ** 6)
    say(f"   Theorem 16.5 on {cases} random families of bounds, exact arithmetic: G_0 equals the integral in display (16.4), "
        f"equals the mean of Phi over parts plus the variance term, and dominates Phi(a) max(F(a), F_part(a)); "
        f"J <= G_0 <= J (1 + log(1 / J)); the converse with a = G_0 / 4; the two example sequences; sharpness")
    say(f"   Proposition 16.7 and display (16.8) on the same families; display (16.1) as an equivalence")
    say(f"   Corollary 16.6: Phi(1709/6265) = {float(PhiF(a)):.7f}, p_min = 3832391969/4623272250 = {float(pmin):.9f}, "
        f"Phi(101/6265) = {float(PhiF(Fr(101, 6265))):.6f} < 0.032 < 0.39056 = 1 - T_0 / B; display (16.6) solves (16.5): as stated")
    assert f"{float(pmin):.9f}".startswith("0.8289349")

if __name__ == "__main__":
    g, elig = build()
    sec12(g)
    say("== Sections 13 to 15 on random trees")
    sec13_random()
    sec14_15_random()
    sec13_example(g, elig)
    S0, alt, lows, order_by = sec16_budgets(g, elig)
    sec14_group(g, elig, S0)
    sec16_crossing(g, elig)
    sec16_jump(g, elig, S0, lows, order_by)
    sec16_coverage()
    say("all checks passed")
