#!/usr/bin/env python3
"""Section 26 of "Synchronized pairs in the Collatz map" (version 1.0, review candidate 3):
an independent check of the statements and of every number quoted there.

Usage: python3 sec26_check.py            (about seven minutes; with the argument "quick" about one minute:
                                          smaller ranges in the chain test and no illustration for Theorem 26.7)

Written from the text of the paper alone. The paper's own programs (contacts.py, test_contacts.py,
outlets.py) were not read.
"""
import sys, random, itertools, functools
from fractions import Fraction as Fr
from math import isqrt, log, log2
import mpmath as mp

mp.mp.dps = 40
def say(*a): print(" ".join(str(x) for x in a), flush=True)
def T(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def wb(b): k = b.bit_length() - 1; return (1 << k) * (k + 1) * (k + 2)          # the weights of Theorem 25.2
def PI(r): return 2 if r == 0 else 2 * 3 ** (r - 1)
CYC = (1, 2)

@functools.lru_cache(None)
def entry(x):
    """First-entry triple on the ordinary cycle: (first cycle vertex, time, odd count)."""
    v, h, j = x, 0, 0
    while v not in CYC: j += v & 1; v = T(v); h += 1
    return (v, h, j)

def parities(y, n):
    out = []
    for _ in range(n): out.append(y & 1); y = T(y)
    return out

def runs_of(word):
    """Even runs e_0, ..., e_a of a parity word with a odd steps."""
    e = [0]
    for p in word:
        if p: e.append(0)
        else: e[-1] += 1
    return e

def runs_fail(word): return any(e >= PI(r) for r, e in enumerate(runs_of(word)))

def need_add(f, u, test):
    """Additions of favorable members that a cell with f favorable and u other members needs."""
    return max(1 + 17 * u // 33 - f, 0) if test == "strict" else max(-(-3 * u // 5) - f, 0)

def cell_ok(f, u, test): return 33 * f > 17 * u if test == "strict" else 5 * f >= 3 * u

def second_odd(y):
    """Prefix length just after the second odd step of y."""
    n = c = 0
    while c < 2: c += y & 1; y = T(y); n += 1
    return n

def freq_pass(y, members, favs, test):
    """The frequency test of Section 24 for y in the list `members` (all through Y)."""
    j = second_odd(y)
    while True:
        cell = [m for m in members if (m - y) % (1 << j) == 0]
        f = sum(1 for m in cell if m in favs)
        if not cell_ok(f, len(cell) - f, test): return False
        if len(cell) == 1: return True
        j += 1

def mult_pass(x, H, L, entry_branch, form="q"):
    """The multiplier restriction of Corollary 25.3 on the odd parent x through H steps.
    form "q": q_i < L (w_b c_i)^(1/3) while the earlier inputs are distinct; form "T": T^i x > x / (L (w_b c_i)^(1/3))."""
    seen = set(); v = x; b = 0
    for i in range(1, H + 1):
        if form != "T" and v in seen: break
        if form == "q1" and v in CYC: break                     # variant: stop at first entry, with c_i = 1
        seen.add(v); b += v & 1; v = T(v)
        c = i + 1 if (entry_branch and form != "q1") else 1
        if form != "T":
            if 8 ** i >= 27 ** b * L ** 3 * wb(b) * c: return False
        else:
            if (v * L) ** 3 * wb(b) * c <= x ** 3: return False
            if v in CYC and L ** 3 * wb(b) * c > x ** 3: break  # no later failure is possible on the cycle
    return True

def gam(a, b):
    den = max(a, 0) + max(b, 0)
    return Fr(max(a + b, 0), den) if den > 0 else Fr(0)

# ---------------------------------------------------------------- the observed graph (Section 26.1)

class Piece:
    def __init__(self, verts, succ):
        self.verts = sorted(verts); self.succ = succ
        term = [v for v in self.verts if v not in succ]
        assert len(term) <= 1                                   # a unique terminal vertex ...
        self.term = term[0] if term else None; self.cyc = None
        if not term:                                            # ... or a unique directed cycle
            v = self.verts[0]; seen = set()
            while v not in seen: seen.add(v); v = succ[v]
            c = [v]; w = succ[v]
            while w != v: c.append(w); w = succ[w]
            self.cyc = tuple(c)
            oncyc = set(c)
            for v0 in self.verts:
                v = v0
                while v not in oncyc: v = succ[v]
        self._lab = {}

    def choices(self, entry_branch):
        """The choices of Lemma 26.1: ("off", (z,)), ("path", vertices ending at z), ("cyc", cycle)."""
        if self.cyc is not None: return [("cyc", self.cyc)] if entry_branch else []
        out = [("off", (self.term,))]
        if entry_branch:
            for p in self.verts:
                path = [p]
                while path[-1] != self.term: path.append(self.succ[path[-1]])
                if all(v % 3 for v in path): out.append(("path", tuple(path)))
        return out

    def labels(self, bnd):
        """Vertex -> (first boundary vertex reached, time, odd count)."""
        if bnd in self._lab: return self._lab[bnd]
        bset = set(bnd); lab = {}
        for v0 in self.verts:
            stack = []; v = v0
            while v not in lab and v not in bset: stack.append(v); v = self.succ[v]
            if v not in lab: lab[v] = (v, 0, 0)
            bv, t, j = lab[v]
            while stack:
                u = stack.pop(); t += 1; j += u & 1; lab[u] = (bv, t, j)
        self._lab[bnd] = lab
        return lab

class Obs:
    """All edges in the first H steps from every positive integer through Z, and its pieces."""
    def __init__(self, X, H, Z=None):
        self.X, self.H = X, H
        self.Y = (3 * X + 1) // 2; self.Z = 501 * self.Y // 500 if Z is None else Z
        succ = {}
        for x in range(1, self.Z + 1):
            v = x
            for _ in range(H): w = T(v); succ[v] = w; v = w
        self.succ = succ
        par = {}
        def find(v):
            r = v
            while par.setdefault(r, r) != r: r = par[r]
            while par[v] != r: par[v], v = r, par[v]
            return r
        for v, w in succ.items(): par[find(v)] = find(w)
        comp = {}
        for v in list(par): comp.setdefault(find(v), []).append(v)
        self.pieces = [Piece(vs, succ) for vs in comp.values()]
        self.of = {v: p for p in self.pieces for v in p.verts}
        self.pX = self.of[X]
        self.rel = [p for p in self.pieces if p.verts[0] <= X]           # pieces with a member through X

class Frag: pass

def build(O, piece, choice, L, test, entry_branch, form="q"):
    """Fragments of a piece under a choice, with their image lists, weights at H, merger trees and candidates."""
    kind, bnd = choice
    lab = piece.labels(bnd)
    byl = {}; src = {}
    for v in piece.verts:
        if v <= O.Z: byl.setdefault(lab[v], []).append(v)
        if v <= O.X: src.setdefault(lab[v], []).append(v)
    frs = []
    for l, mem in sorted(src.items(), key=lambda kv: kv[1]):
        fr = Frag(); fr.piece = piece; fr.kind = kind; fr.lab = l; fr.mem = mem; fr.s = len(mem); fr.all = sorted(byl[l])
        odd = [x for x in mem if x & 1]; fr.f = len(odd)
        fr.list = []; fr.fav = []; fr.u = 0; fr.cand = {}; fr.w = {}; fr.leaves = []; fr.root = None
        if odd:
            il = {lab[T(x)] for x in odd}
            assert len(il) == 1                                 # images of one label lie in one label
            fr.ilab = il.pop(); fr.list = sorted(byl[fr.ilab])
            fr.fav = [y for y in fr.list if y <= O.Y and y % 3 == 2]
            assert fr.fav == sorted(T(x) for x in odd)          # the favorable members are exactly the images
            fr.u = len(fr.list) - len(fr.fav)
            tb = fr.ilab[1]
            if kind == "off": assert tb >= O.H
            evolve(fr, O.H, tb)
            for y in fr.fav:
                x = (2 * y - 1) // 3
                if kind == "off":
                    word = parities(y, tb)
                    gap = True if (entry_branch and not any(word)) else not runs_fail(word)
                else:
                    word = parities(y, tb - 1) if tb > 0 else []
                    gap = True if not any(word) else not runs_fail(word)
                fr.cand[y] = gap and mult_pass(x, O.H, L, entry_branch, form)
        frs.append(fr)
    return frs

class Node:
    def __init__(self, members, favs, kids=(), net=None):
        self.members = tuple(members); self.kids = tuple(kids)
        f = sum(1 for m in members if m in favs)
        self.net = 33 * f - 17 * (len(members) - f) if net is None else net

def evolve(fr, H, tb):
    """Weights of rule (2.3) through time H on one list, then the known mergers up to the boundary."""
    favs = set(fr.fav)
    def omega(mem):
        f = sum(1 for m in mem if m in favs); return max(33 * f - 17 * (len(mem) - f), 0)
    cur = {(y, 0): [y] for y in fr.list}
    w = {y: Fr(1 if y in favs else 0) for y in fr.list}
    node = None
    for k in range(1, max(H, tb) + 1):
        new = {}; prev = {}
        for st, mem in cur.items():
            v, j = st; ns = (T(v), j + (v & 1))
            new.setdefault(ns, []).extend(mem); prev.setdefault(ns, []).append(st)
        if k <= H:
            for ns, mem in new.items():
                assert len(prev[ns]) <= 2                       # at most two children per merger
                den = sum(omega(cur[st]) for st in prev[ns])
                if den > 0:
                    g = Fr(omega(mem), den)
                    for m in mem: w[m] *= g
        else:
            if node is None:
                node = {st: Node(mem, favs) for st, mem in cur.items()}; fr.leaves = list(node.values())
            nn = {}
            for ns, mem in new.items():
                ks = [node[st] for st in prev[ns]]
                assert len(ks) <= 2
                nn[ns] = ks[0] if len(ks) == 1 else Node(mem, favs, ks)
            node = nn
        cur = new
    if node is None:
        node = {st: Node(mem, favs) for st, mem in cur.items()}; fr.leaves = list(node.values())
    roots = list(node.values())
    assert len(roots) == 1, (fr.list, tb, H)                    # the whole list has merged at its boundary
    fr.root = roots[0]; fr.w = w
    for lf in fr.leaves:                                        # the weights in a group add up to its quota
        assert sum(w[m] for m in lf.members) == Fr(max(lf.net, 0), 33)

# ---------------------------------------------------------------- P_i(v): the cell recursion and a direct search

def prefix_odd(j, res):
    y = res if res > 0 else 1 << j
    return sum(parities(y, j))

def P_table(LY, favs, cw, pool, Y, test):
    """Pareto list (additions, weight) by the recursion of Section 26.2."""
    Jmax = Y.bit_length()                                       # ceil(log2(Y + 1))
    def rec(j, res):
        mem = [m for m in LY if (m - res) % (1 << j) == 0]
        cands = [m for m in mem if cw.get(m, 0) > 0]
        if not cands: return [(0, Fr(0))]
        av = sum(1 for p in pool if (p - res) % (1 << j) == 0)
        f = sum(1 for m in mem if m in favs)
        need = need_add(f, len(mem) - f, test) if prefix_odd(j, res) >= 2 else 0
        if j == Jmax:
            assert len(mem) == 1 and av == 0 and need == 0
            return [(0, cw[cands[0]])]
        out = {0: Fr(0)}
        for a, wa in rec(j + 1, res):
            for b, wb_ in rec(j + 1, res + (1 << j)):
                c = max(a + b, need)
                if c <= av and out.get(c, -1) < wa + wb_: out[c] = wa + wb_
        return sorted(out.items())
    return rec(0, 0)

def P_of(table, v): return max(wt for c, wt in table if c <= v)

def P_brute(LY, favs, cw, pool, v, test):
    best = Fr(0); pool = sorted(pool)
    for k in range(0, min(v, len(pool)) + 1):
        for S in itertools.combinations(pool, k):
            mem = LY + list(S); fv = favs | set(S)
            tot = sum((wt for y, wt in cw.items() if wt > 0 and freq_pass(y, mem, fv, test)), Fr(0))
            best = max(best, tot)
    return best

def frag_P(O, fr, pool, test):
    """The function P_i for one fragment and one pool of possible additions."""
    cw = {y: fr.w[y] for y in fr.fav if fr.cand[y]}
    LY = [m for m in fr.list if m <= O.Y]
    key = (id(fr), tuple(sorted(pool)), test)
    if key not in O.__dict__.setdefault("_pc", {}):
        O._pc[key] = P_table(LY, set(fr.fav), cw, pool, O.Y, test)
    tab = O._pc[key]
    return lambda v: P_of(tab, v)

# ---------------------------------------------------------------- the class score of Section 26.3

def node_score(n, selw):
    if not n.kids: return selw.get(n, Fr(0))
    a, b = n.kids
    return gam(a.net, b.net) * (node_score(a, selw) + node_score(b, selw))

def class_score(roots, selw):
    """Greatest final selected weight over binary trees restricting to the known tree of each fragment."""
    memo = {}
    def best(nodes):
        if len(nodes) == 1: return node_score(nodes[0], selw)
        key = tuple(sorted(id(n) for n in nodes))
        if key in memo: return memo[key]
        res = Fr(0)
        opts = [(0, 1, 2, 3) if n.kids else (0, 1) for n in nodes]
        opts[0] = tuple(o for o in opts[0] if o in (0, 2))      # mirror images give the same value
        for asg in itertools.product(*opts):
            left = []; right = []
            for n, o in zip(nodes, asg):
                if o == 0: left.append(n)
                elif o == 1: right.append(n)
                elif o == 2: left.append(n.kids[0]); right.append(n.kids[1])
                else: left.append(n.kids[1]); right.append(n.kids[0])
            if not left or not right: continue
            v = gam(sum(n.net for n in left), sum(n.net for n in right)) * (best(tuple(left)) + best(tuple(right)))
            res = max(res, v)
        memo[key] = res
        return res
    return best(tuple(roots)) if roots else Fr(0)

def all_trees(leaves):
    """All binary trees on a set of labeled leaves, as nested frozensets."""
    leaves = list(leaves)
    if len(leaves) == 1: yield leaves[0]; return
    first, rest = leaves[0], leaves[1:]
    for k in range(len(rest)):
        for other in itertools.combinations(rest, k + 1):
            mine = [first] + [x for x in rest if x not in other]
            for a in all_trees(mine):
                for b in all_trees(list(other)): yield frozenset((a, b))

def restrict(t, keep):
    if not isinstance(t, frozenset): return t if t in keep else None
    r = [x for x in (restrict(c, keep) for c in t) if x is not None]
    return None if not r else (r[0] if len(r) == 1 else frozenset(r))

def as_set(n): return n if not n.kids else frozenset(as_set(k) for k in n.kids)
def leaves_of(n): return [n] if not n.kids else [x for k in n.kids for x in leaves_of(k)]

def tree_value(t, selw):
    if not isinstance(t, frozenset): return t.net, selw.get(t, Fr(0))
    (na, wa), (nb_, wb_) = [tree_value(c, selw) for c in t]
    return na + nb_, gam(na, nb_) * (wa + wb_)

def class_score_brute(roots, selw):
    lv = [x for r in roots for x in leaves_of(r)]; best = Fr(0); cnt = 0
    for t in all_trees(lv):
        if all(restrict(t, set(leaves_of(r))) == as_set(r) for r in roots):
            cnt += 1; best = max(best, tree_value(t, selw)[1])
    return best, cnt

# ---------------------------------------------------------------- the four finite estimates

def select(O, frs, test):
    """Candidates of a class passing the frequency test on its pooled list through Y; returns (set, leaf weights)."""
    mem = [m for fr in frs for m in fr.list if m <= O.Y]; favs = {y for fr in frs for y in fr.fav}
    sel = {y for fr in frs for y in fr.fav if fr.cand[y] and freq_pass(y, mem, favs, test)}
    selw = {}
    for fr in frs:
        for lf in fr.leaves: selw[lf] = sum((fr.w[y] for y in lf.members if y in sel), Fr(0))
    return sel, selw

@functools.lru_cache(None)
def exposed_pair(d, b, D, A):
    """Display (26.3) for the differences (d, b); A is rational."""
    if b == 0: return d >= D
    A = Fr(A); lhs = A.denominator ** 3; rhs = A.numerator ** 3 * wb(abs(b))   # 8^d / 27^b >= A^3 w_|b|
    if d >= 0: lhs *= 8 ** d
    else: rhs *= 8 ** (-d)
    if b > 0: rhs *= 27 ** b
    else: lhs *= 27 ** (-b)
    return lhs >= rhs

def marked(O, fr, lab, D, A):
    bv, t, j = fr.lab
    for v in fr.piece.verts:
        if v <= O.Z:
            bv2, t2, j2 = lab[v]
            if bv2 == bv and exposed_pair(t - t2, j - j2, D, A): return v
    return None

class Est:
    """U_H, V_H, B_H and F_H for one cutoff, one horizon, one L, one frequency test and one branch."""
    def __init__(self, X, H, C, L, test, entry_branch=True, form="q", Z=None, only_pX=False):
        self.O = O = Obs(X, H, Z); self.C = C; self.L = L; self.test = test; self.eb = entry_branch
        if only_pX: O.rel = [O.pX]
        self.data = {}
        for p in O.rel:
            for ch in p.choices(entry_branch):
                self.data[(id(p), ch)] = build(O, p, ch, L, test, entry_branch, form)
        self.ch = {id(p): p.choices(entry_branch) for p in O.rel}
        self.favpos = {id(p): [y for y in p.verts if y <= O.Y and y % 3 == 2] for p in O.rel}

    def subsets(self):
        others = [p for p in self.O.rel if p is not self.O.pX]
        for k in range(len(others) + 1):
            for sub in itertools.combinations(others, k): yield [self.O.pX] + list(sub)

    def U(self):
        O, C = self.O, self.C; best = None; rt = isqrt(C)
        for sub in self.subsets():
            for combo in itertools.product(*[self.ch[id(p)] for p in sub]):
                frs = [fr for p, ch in zip(sub, combo) for fr in self.data[(id(p), ch)]]
                bud = C - sum(fr.s ** 2 for fr in frs)
                if bud < 0 or bud % 2 or any(fr.s > rt for fr in frs): continue
                tab = {0: Fr(0)}
                for fr in frs:
                    pool = [y for p in sub if p is not fr.piece for y in self.favpos[id(p)]] if bud else []
                    P = frag_P_checked(O, fr, pool, self.test) if fr.f else (lambda v: Fr(0))
                    nt = {}
                    for b0, val in tab.items():
                        for v in range(0, min(rt - fr.s, bud // (2 * fr.s)) + 1):
                            b1 = b0 + fr.s * v
                            if b1 > bud: break
                            x = val + (1 + Fr(v, fr.s)) * P(v) ** 2
                            if nt.get(b1, -1) < x: nt[b1] = x
                    tab = nt
                if bud in tab and (best is None or tab[bud] > best): best = tab[bud]
        return best

    def V(self):
        O, C = self.O, self.C; best = None
        inside = set(self.favpos[id(O.pX)])
        pool = [y for y in range(2, O.Y + 1, 3) if y not in inside]
        for ch in self.ch[id(O.pX)]:
            frs = self.data[(id(O.pX), ch)]
            tab = {0: Fr(0)}
            for fr in frs:
                P = frag_P_checked(O, fr, pool, self.test) if fr.f else (lambda v: Fr(0))
                nt = {}
                for used, val in tab.items():
                    v = 0
                    while used + (fr.s + v) ** 2 <= C:
                        W = min(P(v) + v, max(Fr(fr.f + v) - Fr(17 * fr.u, 33), 0))
                        assert W <= fr.s + v
                        key = used + (fr.s + v) ** 2; c = val + (fr.s + v) ** 2 - W * W
                        if key not in nt or nt[key] > c: nt[key] = c
                        v += 1
                tab = nt
            if tab:
                m = min(tab.values())
                if best is None or m < best: best = m
        return None if best is None else C - best

    def partitions(self, frs):
        """Partitions into classes with at most one fragment of each piece and squared sizes adding up to C."""
        C = self.C; classes = []
        def rec(i, tot):
            if tot > C: return
            if i == len(frs):
                if tot == C: yield [list(c) for c in classes]
                return
            fr = frs[i]
            for c in classes:
                if all(g.piece is not fr.piece for g in c):
                    s0 = sum(g.s for g in c); c.append(fr)
                    yield from rec(i + 1, tot + 2 * s0 * fr.s + fr.s ** 2)
                    c.pop()
            classes.append([fr]); yield from rec(i + 1, tot + fr.s ** 2); classes.pop()
        yield from rec(0, 0)

    def configs(self):
        for sub in self.subsets():
            for combo in itertools.product(*[self.ch[id(p)] for p in sub]):
                frs = [fr for p, ch in zip(sub, combo) for fr in self.data[(id(p), ch)]]
                if sum(fr.s ** 2 for fr in frs) > self.C: continue
                labs = {id(p): p.labels(ch[1]) for p, ch in zip(sub, combo)}
                for part in self.partitions(frs): yield part, labs

    def B(self):
        best = None; memo = {}
        for part, _ in self.configs():
            tot = Fr(0)
            for cls in part:
                key = tuple(sorted(id(fr) for fr in cls))
                if key not in memo:
                    live = [fr for fr in cls if fr.f]
                    sel, selw = select(self.O, live, self.test)
                    memo[key] = class_score([fr.root for fr in live], selw)
                tot += memo[key] ** 2
            if best is None or tot > best: best = tot
        return best

    def F(self, D, A, r=None, detail=False):
        O = self.O; best = None; memo = {}; arg = None
        for part, labs in self.configs():
            tot = 0; rows = []
            for cls in part:
                key = tuple(sorted(id(fr) for fr in cls))
                if key not in memo:
                    live = [fr for fr in cls if fr.f]
                    sel, _ = select(O, live, self.test)
                    Uh = sum(fr.u for fr in live)
                    supply = 33 * len(sel) - 17 * Uh >= 16
                    mk = [marked(O, fr, labs[id(fr.piece)], D, A) for fr in cls] if D is not None else []
                    div = r is not None and any(m % (1 << r) == 0 for fr in live for m in fr.list)
                    memo[key] = (supply, [m for m in mk if m is not None], div)
                supply, mk, div = memo[key]
                ok = supply and not mk and not div
                tot += ok; rows.append((cls, supply, mk, div))
            if best is None or tot > best: best, arg = tot, rows
        return (best, arg) if detail else best

# ---------------------------------------------------------------- the actual quantities on the ordinary cycle

def true_population(X, L, test, form="q"):
    """R_P, C and the supplying labels of Section 25.8 for first-entry labels on the ordinary cycle."""
    Y = (3 * X + 1) // 2; Z = 501 * Y // 500
    src = {}; img = {}
    for x in range(1, Z + 1):
        img.setdefault(entry(x), []).append(x)
        if x <= X: src.setdefault(entry(x), []).append(x)
    C = sum(len(m) ** 2 for m in src.values()); RP = Fr(0); rows = []
    for l, mem in sorted(src.items(), key=lambda kv: kv[1]):
        odd = [x for x in mem if x & 1]
        if not odd: continue
        il = entry(T(odd[0])); lst = img[il]; favs = {y for y in lst if y <= Y and y % 3 == 2}
        assert favs == {T(x) for x in odd}
        fr = Frag(); fr.list = lst; fr.fav = sorted(favs)
        evolve(fr, il[1] + 2, il[1])
        sel = []
        for y in fr.fav:
            word = parities(y, il[1] - 1) if il[1] > 0 else []
            gap = True if not any(word) else not runs_fail(word)
            if gap and mult_pass((2 * y - 1) // 3, 10 ** 6, L, True, form) and \
               freq_pass(y, [m for m in lst if m <= Y], favs, test): sel.append(y)
        U = len(lst) - len(favs); wsel = sum((fr.w[y] for y in sel), Fr(0))
        assert wsel >= max(Fr(33 * len(sel) - 17 * U, 33), 0) or not sel            # display (25.14)
        RP += wsel ** 2
        rows.append((l, mem, lst, sel, U, wsel))
    return C, RP, rows

# ---------------------------------------------------------------- Sections 26.1 to 26.4

def preds(v): return [2 * v, (2 * v - 1) // 3] if v % 3 == 2 else [2 * v]

def piece_by_search(X, Z, H, tally):
    """The piece of X found as in the remark after Theorem 26.2, without scanning the interval through Z."""
    memo = {}
    def recorded(v):
        if v in memo: return memo[v]
        layer = [v]; ans = False
        for r in range(H - 1, -1, -1):                          # r inverse steps are still allowed
            if any(u <= Z for u in layer): ans = True; break
            if r == 0: break
            nxt = []
            for u in layer:
                for p in preds(u):
                    if (p + 1) * 2 ** (r - 1) > (Z + 1) * 3 ** (r - 1): tally[0] += 1; continue
                    nxt.append(p)
            layer = nxt
        memo[v] = ans
        return ans
    path = [X]; seen = {X}
    while recorded(path[-1]):
        w = T(path[-1])
        if w in seen: break
        path.append(w); seen.add(w)
    verts = set(path); stack = list(path)
    while stack:
        v = stack.pop()
        for p in preds(v):
            if p not in verts and recorded(p): verts.add(p); stack.append(p)
    return verts

DPCHK = [0, 0]
def frag_P_checked(O, fr, pool, test):
    P = frag_P(O, fr, pool, test)
    key = ("chk", id(fr), tuple(sorted(pool)), test)
    if len(pool) <= 9 and key not in O._pc:
        O._pc[key] = True
        cw = {y: fr.w[y] for y in fr.fav if fr.cand[y]}; LY = [m for m in fr.list if m <= O.Y]
        for v in range(min(len(pool), 4) + 1):
            assert P(v) == P_brute(LY, set(fr.fav), cw, pool, v, test)
            DPCHK[0] += 1; DPCHK[1] += P(v) > P(0)
    return P

def chain(Xs, Ls, tests, Hs, DA, tally):
    """R_P <= B_H <= min(U_H, V_H) <= C, all nonincreasing in H and equal to R_P in the end; the same for F_H."""
    for X in Xs:
        Y = (3 * X + 1) // 2; Z = 501 * Y // 500
        assert Hs[-1] >= max(entry(x)[1] for x in range(1, Z + 1)) + 2
        for L in Ls:
            for test in tests:
                C, RP, rows = true_population(X, L, test)
                prev = None
                for H in Hs:
                    E = Est(X, H, C, L, test)
                    u, v, b = E.U(), E.V(), E.B()
                    assert RP <= b <= min(u, v) and max(u, v) <= C, (X, L, test, H, u, v, b, RP)
                    fs = [E.F(D, A) for D, A in DA]
                    if prev is not None:
                        assert u <= prev[0] and v <= prev[1] and b <= prev[2], (X, L, test, H)
                        assert all(f1 <= f0 for f1, f0 in zip(fs, prev[3]))
                        tally["drops"] += (u < prev[0]) + (v < prev[1]) + (b < prev[2])
                    tally["cases"] += 1; tally["B<min"] += b < min(u, v); tally["U<V"] += u < v; tally["V<U"] += v < u
                    tally["B>R"] += b > RP
                    prev = (u, v, b, fs)
                assert u == v == b == RP                        # eventual equality
                for (D, A), fh in zip(DA, fs):                  # eventual equality of the count
                    cnt = 0
                    for l, mem, lst, sel, U, wsel in rows:
                        if 33 * len(sel) - 17 * U < 16: continue
                        if any(entry(y)[0] == l[0] and exposed_pair(l[1] - entry(y)[1], l[2] - entry(y)[2], D, A)
                               for y in range(1, Z + 1)): continue
                        cnt += 1
                    assert cnt == fh, (X, L, test, D, A, cnt, fh)
                    tally["F"] += 1; tally["Fpos"] += fh > 0

def sec261_264(quick):
    say("Sections 26.1 to 26.4")
    # the pieces: a unique terminal vertex or a unique cycle; restriction of the choices to an earlier horizon
    npiece = nrestr = 0
    for X in (14, 17, 40, 157):
        prev = None
        for H in (1, 2, 3, 5, 8):
            O = Obs(X, H); npiece += len(O.pieces)
            if prev is not None:
                for p in O.pieces:
                    for kind, bnd in p.choices(True):
                        lab = p.labels(bnd); bs = set(bnd)
                        for q in prev.pieces:
                            if q.verts[0] not in lab: continue
                            assert set(q.verts) <= set(lab)     # an earlier piece lies in one later piece
                            inter = [v for v in q.verts if v in bs]
                            if q.cyc is not None: qb = q.cyc
                            elif inter:
                                qb = tuple(v for v in bnd if v in set(q.verts))
                                assert qb[-1] == q.term and all(q.succ[a] == b for a, b in zip(qb, qb[1:]))
                            else: qb = (q.term,)
                            ql = q.labels(qb); part1 = {}; part2 = {}
                            for v in q.verts: part1.setdefault(lab[v], []).append(v); part2.setdefault(ql[v], []).append(v)
                            assert sorted(part1.values()) == sorted(part2.values())
                            nrestr += 1
            prev = O
    say(f"  {npiece} pieces: each has one terminal vertex or one cycle; every choice restricts to a choice at the earlier horizon ({nrestr} cases)")
    for v in range(3, 30000, 3): assert preds(v) == [2 * v]     # a multiple of three has its double as only predecessor
    for x in range(1, 30000): assert 2 * (T(x) + 1) <= 3 * (x + 1)
    tally = [0]; ncmp = 0
    for X, H in ((14, 1), (14, 6), (17, 5), (40, 12), (157, 2), (157, 9), (300, 25), (27, 40)):
        O = Obs(X, H)
        assert piece_by_search(X, O.Z, H, tally) == set(O.pX.verts); ncmp += len(O.pX.verts)
    say(f"  the piece of X found by the inverse search with the pruning rule equals the piece found by scanning in 8 cases ({ncmp} vertices, {tally[0]} branches pruned)")

    # the table of Section 26.4
    table = [(14, 16, 1, (Fr(12), Fr(15), Fr(6))), (14, 16, 3, (Fr(6), Fr(6), Fr(6))),
             (14, 16, 6, (Fr(5701, 1089),) * 3), (17, 21, 5, (Fr(6790, 1089), Fr(5957, 1089), Fr(5957, 1089))),
             (17, 21, 9, (Fr(5957, 1089),) * 3)]
    for X, C, H, want in table:
        Ct, RP, _ = true_population(X, 8, "strict"); assert Ct == C
        E = Est(X, H, C, 8, "strict"); got = (E.U(), E.V(), E.B())
        say(f"  X = {X}, C = {C}, H = {H}: U, V, B = {got[0]}, {got[1]}, {got[2]}; actual R_P = {RP}")
        assert got == want, (got, want)
    same = []
    for form, test in (("T", "strict"), ("q1", "strict"), ("q", "weak")):
        ok = all((lambda E: (E.U(), E.V(), E.B()))(Est(X, H, C, 8, test, form=form)) == want for X, C, H, want in table)
        same.append(ok)
    assert same == [True, True, True]
    say(f"  the table is unchanged by the weaker form of the multiplier restriction: {same[0]}; by testing only up to entry with c_i = 1: {same[1]}; by the weak frequency test: {same[2]}")

    # the text after the table
    C, RP, rows = true_population(14, 8, "strict")
    sel = {y: None for r in rows for y in r[3]}
    wts = {}
    for l, mem, lst, s, U, wsel in rows:
        if s: assert len(s) == 1; wts[s[0]] = wsel
    assert wts == {2: 1, 5: 1, 8: 1, 11: 1, 17: 1, 14: Fr(16, 33)}
    st = lambda y, k: (functools.reduce(lambda v, _: T(v), range(k), y), sum(parities(y, k)))
    assert st(14, 6) == st(15, 6) == (20, 4) and all(st(14, k) != st(15, k) for k in range(6))
    assert entry(14) == entry(15) and 20 == T(13) and parities(20, 2) == [0, 0]
    assert 1 - Fr(5701, 1089) / 6 == Fr(833, 6534) and (1 - Fr(16, 33) ** 2) / 6 == Fr(833, 6534)
    say("  X = 14: images 2, 5, 8, 11, 17 keep weight one, 14 and 15 first meet at time 6 at (20, 4), weight of 14 becomes 16/33; relative loss 833/6534")

    # the example X = 157
    X, H = 157, 2; O = Obs(X, H); assert (O.Y, O.Z) == (236, 236)
    for test in ("strict", "weak"):
        frs = build(O, O.pX, ("cyc", O.pX.cyc), 16, test, True)
        fr = [g for g in frs if 157 in g.mem][0]
        assert set(O.pX.cyc) == {1, 2} and fr.mem == [153, 156, 157] and fr.lab == (2, 24, 11) == entry(157)
        assert fr.list == [228, 229, 230, 236] and fr.ilab == (2, 23, 10) and fr.fav == [230, 236]
        assert fr.cand == {230: True, 236: False} and parities(236, 2) == [0, 0]
        sel, selw = select(O, [fr], test); assert sel == {230} and fr.w[230] == 1
        lf = {l.members[0]: l for l in fr.leaves}; assert len(fr.leaves) == 4
        assert as_set(fr.root) == frozenset((frozenset((frozenset((lf[228], lf[229])), lf[230])), lf[236]))
        assert node_score(fr.root, selw) == 0 and class_score([fr.root], selw) == 0 and Fr(fr.root.net, 33) == Fr(32, 33)
    assert st(228, 3) == st(229, 3) == (86, 1) and st(228, 2) != st(229, 2)
    assert st(230, 5) == st(228, 5) == (65, 2) and st(230, 4) != st(228, 4)
    assert st(236, 14) == st(230, 14) == (11, 6) and st(236, 13) != st(230, 13)
    C157, RP157, rows = true_population(157, 16, "strict")
    row = [r for r in rows if 157 in r[1]][0]; assert row[3] == [230] and row[5] == 0 and row[4] == 2
    say("  X = 157, H = 2: list 228, 229, 230, 236 in one piece; only 230 is selected, with weight one; the known tree gives it final weight 0 against a final quota 32/33")

    # the cell recursion for P_i against a search over all sets of additions
    rng = random.Random(26); nsyn = nup = 0
    for _ in range(300 if quick else 1200):
        Y = rng.randrange(12, 44)
        lst = sorted(rng.sample(range(1, Y + 1), Y // 2))
        favs = {m for m in lst if m % 3 == 2}
        if not favs: continue
        cw = {y: Fr(rng.randrange(0, 5), 4) for y in favs}
        others = [y for y in range(2, Y + 1, 3) if y not in favs]
        pool = rng.sample(others, min(len(others), rng.randrange(2, 9)))
        for test in ("strict", "weak"):
            tab = P_table(lst, favs, cw, pool, Y, test)
            vals = [P_of(tab, v) for v in range(len(pool) + 1)]
            assert vals == [P_brute(lst, favs, cw, pool, v, test) for v in range(len(pool) + 1)]
            nsyn += 1; nup += vals[-1] > vals[0]
    say(f"  the recursion for P_i equals a search over all sets of additions on {nsyn} random lists (additions raise the value in {nup})")

    # the recursion for the class score against all binary trees
    assert sum(1 for _ in all_trees(range(5))) == 105 and sum(1 for _ in all_trees(range(6))) == 945
    ncls = ntree = nord = 0
    for _ in range(60 if quick else 300):
        sizes = rng.choice([(2, 2), (3, 2), (2, 2, 2), (3, 3), (4, 2), (1, 3, 2), (5,), (3, 1, 1), (4, 1)])
        roots = []; selw = {}
        for sz in sizes:
            nodes = []
            for _ in range(sz):
                f, u = rng.choice([(1, 0), (1, 1), (1, 2), (0, 1), (0, 2), (2, 1), (2, 3), (1, 3)])
                nd = Node((), (), net=33 * f - 17 * u); nodes.append(nd)
                selw[nd] = Fr(max(nd.net, 0), 33) * rng.choice([0, Fr(1, 2), 1])
            while len(nodes) > 1:
                a = nodes.pop(rng.randrange(len(nodes))); b = nodes.pop(rng.randrange(len(nodes)))
                nodes.append(Node((), (), kids=(a, b), net=a.net + b.net))
            roots.append(nodes[0])
        bv, cnt = class_score_brute(roots, selw)
        assert class_score(roots, selw) == bv and cnt >= 1
        ncls += 1; ntree += cnt
        lv = [x for r in roots for x in leaves_of(r)]
        vals = {tree_value(t, selw)[1] for t in all_trees(lv) if all(restrict(t, set(leaves_of(r))) == as_set(r) for r in roots)}
        nord += len(vals) > 1
    say(f"  the recursion for the class score equals the maximum over all admissible binary trees in {ncls} random classes ({ntree} trees; the order of mergers changes the weight in {nord})")

    # Theorems 26.2 and 26.3 and Proposition 26.6 on actual populations of the ordinary cycle
    tally = dict.fromkeys(["cases", "drops", "B<min", "U<V", "V<U", "B>R", "F", "Fpos"], 0)
    Hs = [1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 17, 24, 40, 80, 130]
    Xs = range(5, 14) if quick else range(5, 27)
    chain(Xs, (8, 16), ("strict", "weak"), Hs, [(1, Fr(3, 2)), (2, 3), (3, 7)], tally)
    assert tally["drops"] > 0 and tally["B>R"] > 0 and tally["U<V"] > 0 and tally["Fpos"] > 0 and (quick or (tally["B<min"] > 0 and tally["V<U"] > 0))
    say(f"  chain R_P <= B_H <= min(U_H, V_H) <= C with all three nonincreasing in H and equal to R_P in the end: X = {Xs[0]} to {Xs[-1]}, L = 8 and 16, both tests, {len(Hs)} horizons:"
        f" {tally['cases']} cases, {tally['drops']} strict decreases, B below both others in {tally['B<min']}, U < V in {tally['U<V']}, V < U in {tally['V<U']}, B above R_P in {tally['B>R']}")
    say(f"  the count F_H is nonincreasing and ends at the direct count in {tally['F']} cases ({tally['Fpos']} with a positive count); the recursion for P_i was compared with the direct search {DPCHK[0]} more times inside these runs ({DPCHK[1]} with an effect of the additions)")

# ---------------------------------------------------------------- Sections 26.5 and 26.6

RHO = Fr(257, 250)
def dec(x, k=4): return format(float(x), f".{k}e")

def d_least(b, A):
    """Least integer d with (2^d / 3^b)^3 >= A^3 w_|b|, by integer comparison."""
    t = Fr(A) ** 3 * wb(abs(b)) * Fr(27) ** b
    ge = lambda d: (8 ** d * t.denominator >= t.numerator) if d >= 0 else (t.denominator >= t.numerator * 8 ** (-d))
    d = (t.numerator.bit_length() - t.denominator.bit_length()) // 3 - 2
    while not ge(d): d += 1
    assert not ge(d - 1)
    return d

@functools.lru_cache(None)
def b_sums(A):
    A3 = Fr(A) ** 3; Sp = Sn = Fr(0)
    for b in range(1, 2048):
        w = wb(b)
        for sgn in (1, -1):
            d = d_least(sgn * b, A)
            term = Fr(27) ** (sgn * b) * Fr(8) ** (-d)
            assert A3 * w * term <= 1 < 8 * A3 * w * term       # each term is at most 1 / (A^3 w_|b|)
            if sgn > 0: Sp += term
            else: Sn += term
    return Sp, Sn

def E_bounds(D, A):
    """Lower and upper bounds for E of Theorem 26.4: sums through |b| = 2047, without and with the two tails."""
    Sp, Sn = b_sums(A); tail = 1 / (12 * Fr(A) ** 3)
    lo = RHO ** 3 * (Fr(1, 8 ** D) + Sn + Fr(8, 7) * Sp)
    return lo, lo + RHO ** 3 * (1 + Fr(8, 7)) * tail

def sec265(quick):
    say("Sections 26.5 and 26.6")
    assert sum(Fr(1, wb(b)) for b in range(1, 2048)) == 1 - Fr(1, 12)          # the tail of the weights from b = 2048 is 1/12
    a = Fr(6, 7)
    assert 16 * (1 + a / 8 + (a / 8) ** 2) / (1 + a + a * a) == Fr(877, 127)   # display (26.4)
    assert RHO ** 3 < 2                                         # so rho / min(2^D, 2^(1/3) A) < 1 for D >= 1 and A > 1
    assert d_least(-1, 16) == 3 and d_least(1, 16) == 6
    # doubling a comparison integer that is off the cycle; halvings cannot cross entry in a label with an odd member
    assert entry(2) == (2, 0, 0) != (1, 1, 0)
    for y in range(2, 30000):
        e, h, j = entry(y)
        if y > 2: assert entry(2 * y) == (e, h + 1, j)
    nhalf = 0
    for D in range(1, 7):
        for xp in range(1 << D, 60000, 1 << D):
            e, h, j = entry(xp)
            if j >= 1: assert h > D and entry(xp >> D) == (e, h - D, j); nhalf += 1
            else: assert xp == e << h                           # an all-even label is one integer
    rows = [(Fr(66, 10 ** 5), 4, 16, Fr(621, 10 ** 6), Fr(39, 10 ** 6)),
            (Fr(21, 10 ** 6), 6, 64, Fr(971, 10 ** 8), Fr(1129, 10 ** 8))]
    for S, D, A, Eprint, low in rows:
        lo, up = E_bounds(D, A)
        assert lo < up < Eprint and S - Eprint == low
        say(f"  Corollary 26.5, D = {D}, A = {A}: {dec(lo, 5)} <= E <= {dec(up, 5)} < {float(Eprint)}; fraction above {float(S)} - {float(Eprint)} = {float(low)}")
    say(f"  halvings stay before entry in {nhalf} cases of a label with positive odd count; doubling works for every comparison integer except the cycle vertex 1")

def sec266(quick):
    say("  the example of Proposition 26.6 and the finite check of Section 26.9")
    X, C, H = 500, 2684, 300
    out = {}
    for L in (8, 16):
        Ct, RP, rows = true_population(X, L, "strict"); assert Ct == C
        E = Est(X, H, C, L, "strict"); O = E.O
        assert (O.Y, O.Z) == (750, 751) and len(O.pieces) == 1 and set(O.pX.cyc) == {1, 2}
        assert H >= max(entry(x)[1] for x in range(1, O.Z + 1)) + 2
        frs = E.data[(id(O.pX), ("cyc", O.pX.cyc))]
        assert sum(fr.s ** 2 for fr in frs) == C and {tuple(fr.mem) for fr in frs if fr.f} == {tuple(r[1]) for r in rows}
        n0 = E.F(None, None)
        assert n0 == sum(1 for r in rows if 33 * len(r[3]) - 17 * r[4] >= 16)
        assert E.U() == E.V() == E.B() == RP
        out[L] = (E, n0, RP)
    E8, n8, RP8 = out[8]; E16, n16, RP16 = out[16]
    assert n8 == 33
    f, det = E8.F(4, 16, detail=True); assert f == 32
    gone = [(cls, mk) for cls, supply, mk, div in det if supply and mk]
    assert len(gone) == 1
    fr = gone[0][0][0]
    assert 327 in fr.mem and fr.lab == (2, 90, 52) == entry(327) and fr.list == [487, 491] and gone[0][1] == [2]
    assert exposed_pair(90, 52, 4, 16) and not exposed_pair(90, 52, 4, 24)
    assert E8.F(3, 7) == 21 and E16.F(4, 24) == 43
    kept = [cls[0] for cls, supply, mk, div in det if supply and not mk]
    assert all(m % 16 or entry(m)[1] <= 4 for g in kept for m in g.all)        # last sentence of Corollary 26.5 on this example
    only0 = []                                                  # with a huge A only the comparisons with b = 0 can expose
    for D in (1, 2, 3, 4):
        fD, detD = E8.F(D, 10 ** 6, detail=True)
        keptD = [cls[0] for cls, supply, mk, div in detD if supply and not mk]
        assert len(keptD) == fD and all(m % 2 ** D or entry(m)[1] <= D for g in keptD for m in g.all)
        only0.append(fD)
    assert only0 == [24, 33, 33, 33]
    say(f"  with A = 10^6, where only equal odd counts can expose, the counts for D = 1, 2, 3, 4 are {only0} of {n8}; no remaining label has a member through Z divisible by 2^D before entry")
    say(f"  X = 500, C = 2684, H = 300, strict test: L = 8 gives {n8} supplying labels; (D, A) = (4, 16) removes only the label of 327 (triple (2, 90, 52), list 487, 491, witness 2): 32; (3, 7): 21; L = 16, (4, 24): 43 (before marking {n16})")
    # Section 26.9: the two choices of the conditional table
    res = []
    for E, (D, A, r), want, lone in ((E8, (3, 24, 3), (33, 32), 8), (E16, (4, 48, 5), (45, 44), 32)):
        f0 = E.F(D, A); f1, det = E.F(D, A, r, detail=True)
        assert (f0, f1) == want
        extra = [cls[0].list for cls, supply, mk, div in det if supply and not mk and div]
        assert extra == [[lone]] and entry(lone)[1] < r and entry(lone) == (2, lone.bit_length() - 2, 0)
        res.append((f0, f1))
    say(f"  the conditional choices (8, 3, 24, 3) and (16, 4, 48, 5) change the counts from {res[0][0]} to {res[0][1]} and from {res[1][0]} to {res[1][1]}; the extra exclusions are the lists [8] and [32], with entry times 2 and 4")
    var = {}
    for form in ("T", "q1"):
        var[form] = tuple(sum(1 for r in true_population(X, L, "strict", form)[2] if 33 * len(r[3]) - 17 * r[4] >= 16) for L in (8, 16))
    weak = tuple(sum(1 for r in true_population(X, L, "weak")[2] if 33 * len(r[3]) - 17 * r[4] >= 16) for L in (8, 16))
    RPT = true_population(X, 8, "strict", "T")[1]
    selq = {y for r in true_population(X, 8, "strict")[2] for y in r[3]}
    selT = {y for r in true_population(X, 8, "strict", "T")[2] for y in r[3]}
    assert selq < selT
    diff = sorted((2 * y - 1) // 3 for y in selT - selq)
    x = diff[0]; v = x; b = 0; first = None
    for i in range(1, 200):
        b += v & 1; v = T(v)
        if 8 ** i >= 27 ** b * 8 ** 3 * wb(b) * (i + 1): first = (i, b, v); break
    assert len(diff) == 8 and x == 119 and first == (23, 10, 1) and mult_pass(x, 10 ** 6, 8, True, "T") and not mult_pass(x, 10 ** 6, 8, True)
    say(f"  at L = 8 the two forms differ on {len(diff)} parents, the least is {x}: q_i reaches the threshold at i = {first[0]} (odd count {first[1]}, value {first[2]}), yet T^i x stays above x / (L (w c_i)^(1/3)) at every i")
    assert var["T"] == (36, 45) and var["q1"] == (25, 36) and weak == (33, 45) and RPT > RP8
    say(f"  supplying labels for L = 8 and 16 under other readings: weaker form of the multiplier restriction {var['T']}, test only up to entry with c_i = 1 {var['q1']}, weak frequency test {weak}; actual R_P = {float(RP8):.4f} and {float(RP16):.4f}; with the weaker form at L = 8 it is {float(RPT):.4f}")
    return var, weak

# ---------------------------------------------------------------- Section 26.7

def up12(x): return Fr(-((-x.numerator * 10 ** 12) // x.denominator), 10 ** 12)    # round up to a multiple of 1e-12

def stages(eta, g, D0, tail_everywhere):
    """D_h(y) for y mod 3^h, h = 1..6, by the recipe after the display for D_h."""
    prev = {0: D0}
    for h in range(1, 7):
        tail = up12(g * eta ** 24 * (1 + max(prev.values())) / (1 - eta)); cur = {}
        for y in range(3 ** h):
            tot = Fr(0); adm = False
            for a in range(24):
                if (2 ** (a + 1) * y) % 3 == 1:
                    adm = True; tot += up12(g * eta ** a * (1 + prev[((2 ** (a + 1) * y - 1) // 3) % 3 ** (h - 1)]))
            cur[y] = tot + tail if (adm or tail_everywhere) else Fr(0)
        prev = cur
    return prev

def strings_sum(v0, k, amax, eta, g):
    """Sum over nonempty valid strings of at most k blocks from the integer v0 of the products g eta^a."""
    if k == 0: return Fr(0)
    tot = Fr(0)
    for a in range(amax + 1):
        if (2 ** (a + 1) * v0) % 3 == 1:
            tot += g * eta ** a * (1 + strings_sum((2 ** (a + 1) * v0 - 1) // 3, k - 1, amax, eta, g))
    return tot

def rec_sum(h, y, k, amax, eta, g):
    """The same sum in expectation when y is known modulo 3^h and the higher ternary digits are uniform."""
    if k == 0: return Fr(0)
    if h == 0: return sum(g * eta ** a for a in range(amax + 1)) / 3 * (1 + rec_sum(0, 0, k - 1, amax, eta, g))
    tot = Fr(0)
    for a in range(amax + 1):
        if (2 ** (a + 1) * y) % 3 == 1:
            tot += g * eta ** a * (1 + rec_sum(h - 1, ((2 ** (a + 1) * y - 1) // 3) % 3 ** (h - 1), k - 1, amax, eta, g))
    return tot

def all_bases(rmax):
    """Odd b with the number of even steps of v -> v/2, (3v-1)/2 before first reaching one, up to rmax."""
    out = [(1, 0)]; stack = [(2, 1)]
    while stack:
        v, r = stack.pop()
        if v & 1: out.append((v, r))
        if r < rmax: stack.append((2 * v, r + 1))
        if (2 * v + 1) % 3 == 0: stack.append(((2 * v + 1) // 3, r))
    return out

def arrivals(n, f, K, R):
    """All x <= R reaching z_f = T^f n with at most f + K odd steps: (x, odd count, even count)."""
    zf = n
    for _ in range(f): zf = T(zf)
    out = []; stack = [(zf, 0, 0)]; jmax = f + K
    while stack:
        y, j, r = stack.pop()
        if y <= R: out.append((y, j, r))
        rem = jmax - j
        if 2 ** rem * (y + 1) > 3 ** rem * (R + 1): continue    # x + 1 >= (2/3)^odd (y + 1) below this node
        stack.append((2 * y, j, r + 1))
        if rem > 0 and y % 3 == 2: stack.append(((2 * y - 1) // 3, j + 1, r))
    return out

def sec267(quick):
    say("Section 26.7")
    # display (26.5) and the counts (26.6) on actual inverse paths
    Lr = {0: 1, 1: 1, 2: 2}; seen = {}; nn = 0
    for f, mp_ in ((6, 5), (9, 7), (12, 3), (10, 97)):
        n = (mp_ << f) - 1; z = [n]
        for i in range(f): assert z[-1] & 1; z.append(T(z[-1]))
        assert all(z[i] + 1 == Fr(3, 2) ** i * (n + 1) for i in range(f + 1))
        cnt = {}; stack = [(z[f], 0, 0)]; depth = f + 10
        while stack:
            y, j, r = stack.pop(); nn += 1
            b = Fr(2) ** r * Fr(3, 2) ** (f - j) * (n + 1) - y
            assert 1 <= b <= 2 ** r
            if j <= f:
                assert b.denominator == 1 and y >= 2 ** r * Fr(3, 2) ** (f - j) * n
                v = int(b); yy = y
                for _ in range(j + r):
                    assert (v & 1) == (yy & 1)
                    v = v // 2 if v % 2 == 0 else (3 * v - 1) // 2; yy = T(yy)
                assert v == 1 and yy == z[f]
                cnt[(j, r)] = cnt.get((j, r), 0) + 1
                if r <= 2: seen.setdefault(r, set()).add(int(b))
            if j + r < depth:
                stack.append((2 * y, j, r + 1))
                if y % 3 == 2: stack.append(((2 * y - 1) // 3, j + 1, r))
        for (j, r), c in cnt.items(): assert c <= Lr.get(r, 2 ** r)
    assert seen == {0: {1}, 1: {2}, 2: {3, 4}}
    def evens_to_one(b):
        r = 0
        for _ in range(400):
            if b == 1: return r
            if b % 2 == 0: b //= 2; r += 1
            else: b = (3 * b - 1) // 2
        return None
    byr = {}
    for b in range(1, 1 << 12):
        r = evens_to_one(b)
        if r is not None: byr.setdefault(r, []).append(b)
    assert byr[0] == [1] and byr[1] == [2] and byr[2] == [3, 4] and all(max(v) <= 1 << r for r, v in byr.items() if r <= 11)
    assert [len(byr[r]) for r in range(3, 7)] == [2, 3, 4, 6]
    say(f"  display (26.5) and the counts (26.6) on {nn} inverse nodes; b = 1; 2; 3 or 4 for zero, one, two even steps; counts for three to six even steps: {[len(byr[r]) for r in range(3, 7)]}")

    # the constants of the proof
    eta_t = mp.mpf(2) ** mp.mpf("-1.5"); g_t = mp.mpf("1.5") ** mp.mpf("1.5")
    eta = Fr(353554, 10 ** 6); g = Fr(1837118, 10 ** 6)
    mq = lambda x: mp.mpf(x.numerator) / x.denominator
    assert 0 < mq(eta) - eta_t < mp.mpf(10) ** -6 and 0 < mq(g) - g_t < mp.mpf(10) ** -6   # both rounded up
    v_t = g_t / (3 * (1 - eta_t)); D0_t = v_t / (1 - v_t); v = g / (3 * (1 - eta)); D0 = v / (1 - v)
    assert D0_t < mq(D0) and D0 < 18
    D6 = stages(eta, g, Fr(18), True); D6b = stages(eta, g, Fr(18), False)
    bases = all_bases(20)
    assert len(bases) == 1676 and len({b for b, r in bases}) == 1676 and all(b & 1 and b <= 1 << r for b, r in bases)
    assert all(evens_to_one(b) == r for b, r in bases) and sum(1 for b in range(1, 1 << 12, 2) if evens_to_one(b) is not None and evens_to_one(b) <= 11) == sum(1 for b, r in bases if r <= 11)
    part1 = sum(eta ** r * D6[(97 * 2 ** r - b) % 729] for b, r in bases)
    part1b = sum(eta ** r * D6b[(97 * 2 ** r - b) % 729] for b, r in bases)
    rest = sum(D6.values()) * ((2 * eta) ** 21 / (1458 * (1 - 2 * eta)) + eta ** 21 / (1 - eta))
    assert part1b <= part1 < Fr(459178, 10 ** 6) and rest < Fr(21218, 10 ** 6) and part1 + rest < Fr(481, 1000)
    assert part1 > Fr(459177, 10 ** 6) and rest > Fr(21217, 10 ** 6)                   # the printed bounds are the next digits up
    assert D6b[96] == 0 and 96 % 3 == 0                         # 96 is a multiple of three: no string starts at n itself
    # the same expectation with the exact constants (floating point, 40 digits), for comparison
    prev = {0: D0_t}
    for h in range(1, 7):
        cur = {}
        for y in range(3 ** h):
            cur[y] = mp.fsum(g_t * eta_t ** a * (1 + prev[((2 ** (a + 1) * y - 1) // 3) % 3 ** (h - 1)]) for a in range(300) if (2 ** (a + 1) * y) % 3 == 1)
        prev = cur
    exact1 = mp.fsum(eta_t ** r * prev[(97 * 2 ** r - b) % 729] for b, r in bases)
    D6f = {y: float(x) for y, x in D6.items()}; ef = float(eta)
    best = min(range(729), key=lambda res: sum(ef ** r * D6f[((res + 1) * 2 ** r - b) % 729] for b, r in bases))
    say(f"  D_0 = {mp.nstr(D0_t, 8)} < 18; 1,676 bases through 20 even steps; their part {float(part1):.7f} < 0.459178, the rest {float(rest):.7f} < 0.021218, total {float(part1 + rest):.6f} < 0.481")
    say(f"  with the exact constants the part of these bases is {mp.nstr(exact1, 8)}; among all residues modulo 729 the least value of this part is at {best}")
    # the recursion for D_h against an exact average over the next ternary digits
    nrec = 0
    assert best == 96 and mp.mpf("0.4588") < exact1 < mp.mpf("0.4590")
    for b, r0 in sorted(bases, key=lambda br: (br[1], br[0]))[:5] + [br for br in bases if br[1] == 12][:2]:
        for K, amax in ((7, 5), (8, 3)):
            reps = 3 ** (K - 6)
            avg = sum(strings_sum(2 ** r0 * (96 + 729 * t + 1) - b, K, amax, eta, g) for t in range(reps)) / reps
            assert avg == rec_sum(6, (97 * 2 ** r0 - b) % 729, K, amax, eta, g); nrec += 1
    say(f"  the recursion for D_h equals the average over the next two ternary digits of the direct sum over strings, in {nrec} cases (strings of at most 7 and 8 blocks)")
    # the remaining inequalities
    assert 10 ** 120 < 2 ** 27 * 392293 ** 20                                          # 2^(-27/20) < 0.392293
    assert Fr(3, 2) ** (27 * 523) < (3 * Fr(10 ** 6 - 392293, 10 ** 6)) ** (477 * 20)
    lhs = mp.mpf(27) / 20 * 523 * mp.log(mp.mpf(3) / 2); rhs = 477 * mp.log(3 * (1 - mp.mpf(2) ** (-mp.mpf(27) / 20)))
    assert lhs < rhs and rhs - lhs < mp.mpf("0.19")
    assert Fr(1504, 1000) ** 3 * Fr(49, 100) ** 2 < 1                                  # 0.49^(-2/3) > 1.504
    assert max(Fr(2, 8), 3 / Fr(3, 2) ** 6) < Fr(264, 1000) and Fr(264, 1000) + Fr(1, 8) + Fr(4, 64) + Fr(1, 4) < Fr(702, 1000)
    def cnt15(u):                                               # 1 + floor(log_{3/2} u) for rational u >= 1
        c = 0
        while Fr(3, 2) ** (c + 1) <= u: c += 1
        return 1 + c
    worst = max(Fr(cnt15(Fr(k, 1000)), 1) / Fr(k, 1000) ** 3 for k in range(2000, 40001))
    assert worst == 3 / Fr(3, 2) ** 6 and all(Fr(cnt15(Fr(k, 100))) <= Fr(k, 100) ** 3 for k in range(100, 6000))
    assert all(2 + Fr(1, 4) * Fr(k, 1000) ** 3 < Fr(k, 1000) ** 3 for k in range(1500, 2000))
    assert Fr(1, 4) + Fr(702, 1000) < 1 and 3 * 16 < 81                                # 3^(1/4) * (2/3) < 1
    al = mp.log(3) / mp.log(2)
    assert 4 * (al - 1) / (4 - al) > mp.mpf(477) / 523 + mp.mpf("0.05")
    say(f"  (3/2)^(27*523/20) < (3(1 - 2^(-27/20)))^477: logarithms {mp.nstr(lhs, 9)} < {mp.nstr(rhs, 9)}; 0.49^(-2/3) = {mp.nstr(mp.mpf('0.49') ** (-mp.mpf(2) / 3), 6)} > 1.504; small-count ratio at most 3/(3/2)^6 = {float(3 / Fr(3, 2) ** 6):.4f}; 0.264 + 1/8 + 1/16 + 1/4 = 0.7015")
    # paths of 2^k - 1 at horizon k: when the piece is the path alone, all four estimates are one at C = 1
    iso = []
    for k in range(6, 11 if quick else 15):
        n = 2 ** k - 1; E = Est(n, k, 1, 8, "strict", only_pX=True); z = [n]
        for i in range(k + 1): z.append(T(z[-1]))
        if E.O.pX.verts == sorted(z):
            for L in (8, 16):
                for test in ("strict", "weak"):
                    for eb in (True, False):
                        E = Est(n, k, 1, L, test, entry_branch=eb, only_pX=True)
                        assert E.U() == E.V() == E.B() == 1 and E.F(1, Fr(101, 100)) == 1 and E.F(3, 7) == 1
            iso.append(k)
    assert iso == [k for k in range(6, 11 if quick else 15) if k % 2 == 0]
    say(f"  for n = 2^k - 1 at horizon k the piece of n is its own path for k in {iso} (k from 6 on); there U = V = B = 1 and F = 1 with C = 1, for both branches, both tests, both L")
    # how large q must be for the long-string step: the expectation of the long sum is at most a constant times
    # g_s^K / (3 (1 - eta_s))^m, with K and m as in the statement and the proof
    ls1 = mp.mpf(27) / 20 * mp.log(mp.mpf(3) / 2); ls2 = mp.log(3 * (1 - mp.mpf(2) ** (-mp.mpf(27) / 20)))
    def long_log(q):
        H = 523 * q // 1000; f = H + 1
        return int(mp.floor((H + 2) / al)) * ls1 - int(mp.floor((q - f - mp.sqrt(q)) / al)) * ls2
    qs = list(range(2 * 10 ** 6, 4 * 10 ** 7 + 1, 2000))
    vals = [long_log(q) for q in qs]
    last_pos = max(q for q, x in zip(qs, vals) if x >= 0)
    assert 10 ** 7 < last_pos < 1.2 * 10 ** 7 and vals[-1] < -1000 and long_log(72) > 3 and long_log(10 ** 6) > 200
    slope = (523 * ls1 - 477 * ls2) / 1000 / al
    say(f"  the main factor of the long sum has logarithm {mp.nstr(slope, 4)} q + {mp.nstr(ls2 / al, 4)} sqrt(q) + O(1): it is {mp.nstr(long_log(72), 4)} at q = 72, {mp.nstr(long_log(10 ** 6), 5)} at q = 10^6, and negative only from about q = {last_pos} on")
    if quick: return
    # an illustration at accessible sizes: conclusion 1 through height 8n for every n of the progression
    for q in (36, 40):
        H = 523 * q // 1000; f = H + 1; K = int(mp.floor((H + 2) / al)); tot = low_ok = max_ok = 0
        cands = [x for x in range(2 ** f - 1, 2 ** q + 1, 2 ** f) if x > 2 ** (q - 1) and x % 729 == 96]
        for n in cands:
            z1 = T(n); Z = 501 * z1 // 500; arr = arrivals(n, f, K, 8 * n)
            low = sorted(x for x, j, r in arr if x <= Z); tot += 1
            if low != [n, z1]: continue
            low_ok += 1
            for x, j, r in arr:                                 # w >= sigma (n + 1 - (2/3)^f) (1 - 2j/(3n)) when no input is below n/2
                if j > f: assert x * 3 ** j * 3 * n >= 2 ** (r + j - f) * ((n + 1) * 3 ** f - 2 ** f) * (3 * n - 2 * j)
            lab = {}; good = True; C = 0
            for x, j, r in sorted(arr):
                C += 2 * lab.get((j + r, j), 0) + 1; lab[(j + r, j)] = lab.get((j + r, j), 0) + 1
                if x != n and C * n ** 3 >= x ** 3: good = False; break
            max_ok += good
            assert not good or (lab[(f, f)] == 1 and lab[(f - 1, f - 1)] == 1)   # n and z_1 are alone in their labels
        assert tot == {36: 89, 40: 360}[q] and low_ok == tot and max_ok == tot
        say(f"  illustration, q = {q}, f = {f}, K = {K}: of {tot} integers of the progression, {low_ok} have only n and z_1 through Z, and {max_ok} of them have the unique maximum at n through height 8n")

# ---------------------------------------------------------------- Section 26.8

def stops(n):
    v = n; i = 0; below = None
    while v != 1:
        v = T(v); i += 1
        if below is None and v < n: below = i
    return below, i

def small_ratio(n, q):
    """2^i < 3^(odd count) for 1 <= i <= q: the largest multiplier of the rule (25.7) is then at time zero."""
    v = n; J = 0
    for i in range(1, q + 1):
        J += v & 1; v = T(v)
        if 2 ** i >= 3 ** J: return False
    return True

def sec268(quick):
    say("Section 26.8")
    assert small_ratio(2 ** 71 + 14 * 2 ** 38 - 1, 72) and small_ratio(2 ** 72 - 1, 72) and not small_ratio(27, 72)
    n = 2 ** 71 + 14 * 2 ** 38 - 1; q = 72; H = 523 * q // 1000; f = H + 1
    assert n % 729 == 96 and (n + 1) % 2 ** f == 0 and (H, f, f + H) == (37, 38, 75) and 2 ** 71 < n <= 2 ** 72
    z = [n]
    for i in range(f): assert z[-1] & 1; z.append(T(z[-1]))
    assert z[f] == 11603727917213776536865331933 == 3 ** 38 * ((n + 1) >> 38) - 1
    Z = 501 * z[1] // 500; assert Fr(3, 2) ** 37 < Fr(n, 1000)
    total = more = 0; low = []; c = {}; stack = [(z[f], 0, 0)]; near = []; cap = n << 20
    while stack:
        y, j, r = stack.pop(); total += 1
        if j > f:
            more += 1; c[(j - f, r)] = c.get((j - f, r), 0) + 1
            assert 1000 * y >= 999 * Fr(2) ** r * Fr(2, 3) ** (j - f) * n
        if y <= Z: low.append(y)
        if y <= cap: near.append((y, j, r))
        if j + r < 75:
            if r < 26: stack.append((2 * y, j, r + 1))
            if y % 3 == 2: stack.append(((2 * y - 1) // 3, j + 1, r))
    assert total == 2210296 and more == 556773 and sorted(low) == [n, z[1]]
    assert all(Fr(999, 1000) * 2 ** r * Fr(2, 3) ** k * n > Z for k in range(1, 38) for r in range(27, 38 - k))
    assert all(v <= 2 ** r for (k, r), v in c.items())
    s = Fr(1000, 999) ** 3 * sum(Fr(c.get((k, r), 0) if r <= 26 else 2 ** r) ** 2 * Fr(27, 8) ** k / 8 ** r
                                 for k in range(1, 38) for r in range(0, 38 - k))
    assert Fr(1708, 10 ** 5) < s < Fr(1709, 10 ** 5) and s + Fr(702, 1000) < 1
    # directly: every arrival through age 75 below 2^20 n is among the enumerated nodes, and the ratio C_R n^3 / R^3 stays below one
    assert Fr(999, 1000) * 2 ** 27 * Fr(2, 3) ** 10 > 2 ** 20
    lab = {}; C = 0; top = (0, 1)
    for x, j, r in sorted(near):
        key = (j + r, j); C += 2 * lab.get(key, 0) + 1; lab[key] = lab.get(key, 0) + 1
        if x != n:
            assert C * n ** 3 < x ** 3
            if C * top[1] ** 3 > top[0] * x ** 3: top = (C, x)
    assert len(near) == 209320 and sorted(near)[0][0] == n and top == (2, z[1]) and max(lab.values()) == 11523
    say(f"  directly, for the same integer: {len(near)} arrivals through age 75 lie below 2^20 n; C_R n^3 / R^3 is below one at each of them except n, and largest at z_1 ({2 * n ** 3 / z[1] ** 3:.4f}); the largest label has {max(lab.values())} members")
    assert stops(n) == (124, 477) and all(2 ** r * Fr(3, 2) ** (f - j) * n > Z for j in range(f + 1) for r in (27,))
    say(f"  n = 2^71 + 14*2^38 - 1: {total} inverse nodes to depth 75 with at most 26 even inversions, {more} with more than 38 odd ones, only n and z_1 through Z; weighted sum {float(s):.7f} < 0.01709; below itself at step 124, at one at step 477")
    n = 2 ** 72 - 1; z = [n]
    for i in range(74): z.append(T(z[-1]))
    assert all(v & 1 for v in z[:72]) and z[72] == 3 ** 72 - 1 and z[73] == z[72] // 2 and z[74] == (3 ** 72 - 1) // 4
    Z = 501 * z[1] // 500; assert [v for v in z[:74] if v <= Z] == [n, z[1]]
    count = low = deep = 0
    for i in range(74):
        for p in preds(z[i]):
            if i > 0 and p == z[i - 1]: continue
            stack = [(p, 1)]
            while stack:
                v, dep = stack.pop(); r = 72 - dep
                if (v + 1) * 2 ** r > (Z + 1) * 3 ** r: continue
                count += 1; low += v <= Z; deep = max(deep, dep)
                if dep < 72: stack.extend((u, dep + 1) for u in preds(v))
    assert count == 621034 and low == 0 and deep == 61     # no node survives the pruning beyond depth 61
    v = (n - 1) // 2; w = v
    for i in range(73): w = T(w)
    assert v == 2 ** 71 - 1 and w == z[74] and parities(v, 73) == [1] * 71 + [0, 1] and Fr(n, v) ** 3 > 8
    assert all((i + 1) * n ** 3 < z[i] ** 3 for i in range(1, 73)) and 74 * n ** 3 < z[73] ** 3 and z[73] > 10 * n
    assert stops(n) == (268, 600)
    say(f"  n = 2^72 - 1: path z_0 to z_73 with z_72 = 3^72 - 1; {count} other inverse nodes within depth 72 after pruning (the deepest at depth {deep}), {low} of them through Z; 2^71 - 1 reaches z_74 in 73 steps; below itself at step 268, at one at step 600")
    return count

# ---------------------------------------------------------------- Section 26.9

def sec269(quick):
    say("Section 26.9")
    X0 = 2 ** 71
    assert RHO * Fr(3 * X0 + 1, 2) <= Fr(1542001, 10 ** 6) * X0 and Fr(501, 500) * Fr(3 * X0 + 1, 2) <= Fr(1503001, 10 ** 6) * X0
    assert Fr(1500016, 10 ** 6) * (1 + Fr(5, 16 * 2 ** 71)) < Fr(1503, 1000) and Fr(3, 2) + Fr(1, 2 ** 16) < Fr(1500016, 10 ** 6)
    S1, S2 = Fr(66, 10 ** 5), Fr(21, 10 ** 6)
    for S, D, A, r, want in ((S1, 4, 24, 5, Fr(2114, 10 ** 7)), (S2, 6, 96, 6, Fr(175, 10 ** 8))):
        lo, up = E_bounds(D, A); val = S - up - (Fr(1542001, 10 ** 6) / 2 ** r) ** 3
        assert want <= val < want + Fr(1, want.denominator)
        say(f"  Proposition 26.8, D = {D}, A = {A}, r = {r}: E <= {dec(up, 5)}; {float(S)} - E - (1.542001/2^r)^3 = {dec(val, 5)} >= {float(want)}")
    a = Fr(6, 7); Sa = 1 + a + a * a
    for L, qs, D, A, r, want in ((8, Fr(401798, 10 ** 7), 3, 24, 3, Fr(12145, 10 ** 8)), (16, Fr(23598, 10 ** 7), 4, 48, 5, Fr(661, 10 ** 8))):
        lo, up = E_bounds(D, A)
        val = (qs - Fr(877, 127) * up - Fr(8, 8 ** r) / Sa * (Fr(1503001, 10 ** 6) ** 3 + Fr(1542001, 10 ** 6) ** 3 * (a / 8 + (a / 8) ** 2))) / 16
        assert want <= val < want + Fr(1, want.denominator)
        say(f"  conditional table, L = {L}, q_* = {float(qs)}, D = {D}, A = {A}, r = {r}: {dec(val, 5)} >= {float(want)}")
    # Lemma 26.9: the integer inequality and the two moves
    sd = lambda d: Fr(max(4 * d - d * d, 0), 3)
    worst = max(8 * n + sd(d) - d * d for d in range(1, 60) for n in range(0, d + 1) if not (d == n and d > 1))
    assert worst == 8 and max(8 * n + sd(d) - d * d for d in range(1, 60) for n in range(0, d + 1)) == 16
    nmove = nmove2 = 0
    for v in range(4, 200000, 4):
        e = (v & -v).bit_length() - 1; w = v >> e; lab = entry(v)
        if lab[1] < e + 2: continue                             # the first odd step lies in the testing segment
        v1 = v + (1 << (e - 2))
        assert entry(v1) == lab and (v1 - v) % 3 and v1 * 4 * w == v * (4 * w + 1); nmove += 1
        if e >= 4:
            v2 = v1 + (1 << (e - 4))
            assert entry(v2) == lab and len({v % 3, v1 % 3, v2 % 3}) == 3 and v2 * 16 * w == v * (16 * w + 5); nmove2 += 1
    # division by 2^r keeps labels distinct, also through entry
    for r in range(1, 7):
        img = {}
        for v in range(1 << r, 40000, 1 << r):
            assert img.setdefault(entry(v >> r), entry(v)) == entry(v)
    say(f"  Lemma 26.9: 8n + s_d - d^2 <= 8 outside d = n > 1, and at most 16 in all; the move by two halvings keeps the label in {nmove} cases and the second move in {nmove2}; division by 2^r keeps labels distinct")

if __name__ == "__main__":
    quick = len(sys.argv) > 1 and sys.argv[1] == "quick"
    sec261_264(quick); sec265(quick); sec266(quick); sec267(quick); sec268(quick); sec269(quick)
    say("all checks passed")
