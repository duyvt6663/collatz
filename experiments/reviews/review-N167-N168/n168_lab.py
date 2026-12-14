# Independent finite tests of N168's defeat order, descent and min-side search.
# For a seed w with a nonrepeating prefix of N steps, take z = T^N(w) and the inverse tree S of z to depth N+EXTRA.
# Every y in S meets w, and the exact relative corrected height is r(y) = 1/P_s(y) where T^s(y) = z
# (H(y) = H(z)/P_s(y) on an escaping orbit; on finite data h_s(y) = z/P_s(y) exactly for +1 maps).
import random
from fractions import Fraction as F
random.seed(20261215)
N, EXTRA = 28, 10      # depth of the inverse tree is N+EXTRA (reduced for the 3x+/-1 maps below)

def T(x, m, c): return x//2 if x % 2 == 0 else (m*x + c)//2
def orbit(x, m, c, n):
    out = [x]
    for _ in range(n): x = T(x, m, c); out.append(x)
    return out
def preds(z, m, c):
    out = [2*z]
    q, r = divmod(2*z - c, m)
    if r == 0 and q > 0 and q % 2 == 1: out.append(q)
    return out

def run(name, m, c, seeds, n=None, extra=None):
    global N, EXTRA
    if n: N, EXTRA = n, extra
    st = dict(seeds=0, sample=0, ratio_checks=0, tie_groups=0, tie_pairs_equal_time_count=0,
              multi_strict_min=0, descents=0, descent_unique_end=0, strict_end_set_sizes=[],
              G_seeds=0, G_s0_defeats=0, defeats_short_e=0, defeats_short_s=0, branch_a_only=0, branch_b_only=0, both_branches=0,
              minside_search_agrees=0, defeater_le_h=0, defeater_gt_h=0)
    for w in seeds:
        o = orbit(w, m, c, N)
        if len(set(o)) < len(o): continue
        z = o[-1]
        # inverse tree with odd counts
        S = {z: (0, 0)}; front = [(z, 0, 0)]
        for d in range(N + EXTRA):
            nf = []
            for (y, s, A) in front:
                for p in preds(y, m, c):
                    A2 = A + (p & 1)
                    assert p not in S, 'z periodic?'
                    S[p] = (s + 1, A2); nf.append((p, s + 1, A2))
            front = nf
        assert w in S and S[w][0] == N
        st['seeds'] += 1; st['sample'] += len(S)
        r = {y: F(2**s, m**A) for y, (s, A) in S.items()}          # relative corrected height
        ow = {x: k for k, x in enumerate(o)}
        Pw = [F(m**sum(x & 1 for x in o[:e]), 2**e) for e in range(N + 1)]
        def first_meet(y):
            s, A = 0, 0
            while y not in ow:
                A += y & 1; y = T(y, m, c); s += 1
            return ow[y], s, A
        # ratio from the first meeting equals r(w)/r(y)
        meets = {}
        for y in S:
            e, s, A = first_meet(y)
            meets[y] = (e, s, A)
            assert F(m**A, 2**s) / Pw[e] == r[w] / r[y]; st['ratio_checks'] += 1
        # ties: equal r implies equal time and equal odd count, and a meeting at equal time
        groups = {}
        for y in S: groups.setdefault(r[y], []).append(y)
        for key, g in groups.items():
            if len(g) > 1:
                st['tie_groups'] += 1
                for a, b in zip(g, g[1:]):
                    assert S[a] == S[b]
                    oa, ob = orbit(a, m, c, S[a][0]), orbit(b, m, c, S[b][0])
                    k = next(k for k in range(len(oa)) if oa[k] == ob[k])
                    assert sum(x & 1 for x in oa[:k]) == sum(x & 1 for x in ob[:k])
                    st['tie_pairs_equal_time_count'] += 1
        rmin = min(r.values()); mins = groups[rmin]
        if len(mins) > 1: st['multi_strict_min'] += 1
        least = min(S, key=lambda y: (r[y], y))
        # descents: lexicographic defeats end at the unique least pair; strict-only descents may end at several minimizers
        order = sorted(S, key=lambda y: (r[y], y))
        rank = {y: i for i, y in enumerate(order)}
        strict_ends = set()
        for _ in range(40):
            u = random.choice(order)
            while rank[u] > 0:
                u = order[random.randrange(rank[u])]               # any defeater (smaller pair)
            st['descents'] += 1; st['descent_unique_end'] += (u == least)
            v = random.choice(order)
            while r[v] > rmin:
                v = random.choice([y for y in order[:rank[v]] if r[y] < r[v]][:200])
            strict_ends.add(v)
        st['strict_end_set_sizes'].append(len(strict_ends))
        # defeats of w; under (truncated) growth there is no defeat with s = 0
        defeats = [y for y in S if (r[y], y) < (r[w], w)]
        hw = F(z) * r[w]                                            # finite corrected height of w at z
        for y in defeats:
            if y <= hw: st['defeater_le_h'] += 1
            else: st['defeater_gt_h'] += 1
        G = all(Pw[e] > 1 for e in range(1, N + 1))
        if G and defeats:
            st['G_seeds'] += 1
            st['G_s0_defeats'] += sum(1 for y in defeats if meets[y][1] == 0)
            es = [(meets[y][0], meets[y][1]) for y in defeats]
            st['defeats_short_e'] += sum(1 for e, s in es if e < s)
            st['defeats_short_s'] += sum(1 for e, s in es if s < e)
            B = min(min(e, s) for e, s in es)
            # min-side search: (a) e <= B: T^e(w) on y's path; (b) s <= B: T^s(y) on w's path
            oset = {y: set(orbit(y, m, c, S[y][0])) for y in S}
            ya = [y for y in S if any(o[e] in oset[y] for e in range(B + 1))]
            yb = [y for y in S if any(orbit(y, m, c, B)[s] in ow for s in range(B + 1))]
            found = [y for y in set(ya) | set(yb) if (r[y], y) < (r[w], w)]
            if bool(found) == bool(defeats): st['minside_search_agrees'] += 1
            fa = [y for y in ya if (r[y], y) < (r[w], w)]; fb = [y for y in yb if (r[y], y) < (r[w], w)]
            st['branch_a_only' if fa and not fb else 'branch_b_only' if fb and not fa else 'both_branches'] += 1
    st['strict_end_set_sizes'] = (min(st['strict_end_set_sizes']), max(st['strict_end_set_sizes']))
    print(name, st)

lab = []
for x in range(3, 2000, 2):
    o = orbit(x, 5, 1, 3000)
    if len(set(o)) == len(o): lab.append(x)
    if len(lab) >= 25: break
run('5x+1 (escaping-looking seeds)', 5, 1, lab)
run('3x+1 (finite prefixes)', 3, 1, [random.randrange(10**6, 10**9) for _ in range(25)], 18, 6)
run('3x-1 mirror (finite prefixes)', 3, -1, [random.randrange(10**6, 10**9) for _ in range(25)], 18, 6)
