#!/usr/bin/env python3
"""Exact checks of every identity and inequality W248 uses, for 3x+1 (sg=+1) and 3x-1 (sg=-1).
T(x)=x/2 (even), (3x+sg)/2 (odd). All arithmetic exact (int / Fraction)."""
import random, itertools, math
from fractions import Fraction as F
random.seed(248)

BLOCKS = ["110", "1110", "111100", "11110", "1111100"]  # each has every prefix pure height >=1 and net >=1
def make_word(nb):
    return "".join(random.choice(BLOCKS) for _ in range(nb))

def start_for_word(w, sg):
    """least residue r mod 2^n whose T-parity vector (3x+sg) is w; solved bit by bit (inverse)."""
    n = len(w); r = 0
    for k in range(1, n + 1):
        for cand in (r, r + (1 << (k - 1))):
            x = cand; ok = True
            for i in range(k):
                b = x & 1
                if b != int(w[i]): ok = False; break
                x = (3 * x + sg) // 2 if b else x // 2
            if ok: r = cand; break
        else: raise RuntimeError
    return r

def run(x0, n, sg):
    xs = [x0]; bits = []
    for _ in range(n):
        x = xs[-1]; b = x & 1; bits.append(b)
        xs.append((3 * x + sg) // 2 if b else x // 2)
    return xs, bits

def piece_C(bits, s, e, sg):
    C = 0
    for i, t in enumerate(bits[s:e]):
        C = 3 ** t * C + sg * t * 2 ** i
    return C

def relations(Cs, K):
    """basis (rational row echelon) of span of integer v with |v_j|<=K, sum v_j C_j = 0"""
    m = len(Cs); vecs = []
    for v in itertools.product(range(-K, K + 1), repeat=m):
        if any(v) and sum(a * c for a, c in zip(v, Cs)) == 0: vecs.append([F(a) for a in v])
    return rref(vecs)

def rref(rows):
    rows = [r[:] for r in rows]; basis = []; piv = []
    for r in rows:
        for b, p in zip(basis, piv):
            if r[p] != 0: c = r[p]; r = [x - c * y for x, y in zip(r, b)]
        nz = [i for i, x in enumerate(r) if x != 0]
        if not nz: continue
        p = nz[0]; c = r[p]; r = [x / c for x in r]
        for k in range(len(basis)):
            if basis[k][p] != 0:
                c2 = basis[k][p]; basis[k] = [x - c2 * y for x, y in zip(basis[k], r)]
        basis.append(r); piv.append(p)
    return basis

def in_span(v, basis):
    return len(rref(basis + [v])) == len(rref(basis))

def express(v, gens):
    """solve v = sum a_i gens_i exactly (gens independent); returns coefficients"""
    m = len(v); k = len(gens)
    A = [[gens[i][j] for i in range(k)] + [v[j]] for j in range(m)]
    # gaussian elimination
    row = 0; pivs = []
    for col in range(k):
        pr = next((r for r in range(row, m) if A[r][col] != 0), None)
        if pr is None: continue
        A[row], A[pr] = A[pr], A[row]
        c = A[row][col]; A[row] = [x / c for x in A[row]]
        for r in range(m):
            if r != row and A[r][col] != 0:
                c2 = A[r][col]; A[r] = [x - c2 * y for x, y in zip(A[r], A[row])]
        pivs.append(col); row += 1
    for r in range(row, m): assert A[r][-1] == 0, "not in span"
    sol = [F(0)] * k
    for r, col in enumerate(pivs): sol[col] = A[r][-1]
    return sol

stats = dict(paths=0, Crec=0, Zid=0, Rbound=0, Cbound=0, Cbound_sharp=0, subst=0, subst_term=0,
             relpaths=0)
for sg in (1, -1):
    for trial in range(150):
        w = make_word(random.randint(4, 14)); n = len(w)
        r = start_for_word(w, sg)
        x0 = r + (1 << n) * random.randint(1, 1 << random.randint(4, 40))
        xs, bits = run(x0, n, sg)
        assert "".join(map(str, bits)) == w
        assert all(x >= x0 for x in xs), "path not high"
        stats["paths"] += 1
        # pieces: cut at block boundaries into m pieces; make some equal pieces by construction occasionally
        m = random.randint(2, 6)
        cuts = sorted(random.sample(range(1, n), m - 1)); bnd = [0] + cuts + [n]
        A = [0]
        for b in bits: A.append(A[-1] + b)
        Cs = []
        for j in range(m):
            s, e = bnd[j], bnd[j + 1]; l = e - s; a = A[e] - A[s]
            C = piece_C(bits, s, e, sg); Cs.append(C)
            # definition 2^l x_e = 3^a x_s + C (C carries the sign of sg)
            assert 2 ** l * xs[e] == 3 ** a * xs[s] + C; stats["Crec"] += 1
            # (2)-type bound: |C|/2^l <= sum over odd i of x_e/(3 x_i) (sg=+1 exactly; sg=-1 up to factor prod (1-1/(3x))^-1)
            lhs = F(abs(C), 2 ** l)
            sharp = sum(F(xs[e], 3 * xs[i]) for i in range(s, e) if bits[i])
            corr = 1
            if sg == -1:
                for i in range(s, e):
                    if bits[i]: corr *= F(3 * xs[i], 3 * xs[i] - 1)
            assert lhs <= sharp * corr; stats["Cbound_sharp"] += 1
            Bj = F(xs[e], x0)
            assert lhs <= Bj * a / 3 * corr; stats["Cbound"] += 1
            if a:
                key = "maxratio_Cbound_" + ("plus" if sg == 1 else "minus")
                stats[key] = max(stats.get(key, 0.0), float(lhs / (Bj * a / 3)))
        # Z identity: Z = 2^n 3^{-A_n} x_n = x0 + sum_j 2^{s_j} 3^{-A_{e_j}} C_j
        Z = F(2 ** n * xs[n], 3 ** A[n])
        U = [F(2 ** bnd[j], 3 ** A[bnd[j + 1]]) for j in range(m)]
        assert Z == x0 + sum(u * c for u, c in zip(U, Cs)); stats["Zid"] += 1
        # product bound and per-odd contribution
        for i in range(n + 1):
            assert F(2 ** i * xs[i], 3 ** A[i]) <= x0 * (1 + F(1, 3 * x0)) ** n
            if i < n and bits[i]:
                contrib = F(2 ** i, 3 ** (A[i] + 1))
                assert contrib <= F(2 ** i * xs[i], 3 ** A[i]) / (3 * xs[i]) * (1 if sg == 1 else F(3 * xs[i], 3 * xs[i] - 1))
        stats["Rbound"] += 1
        # greedy J modulo R (K=2) and substitution identity
        Rb = relations(Cs, 2) if m <= 5 else rref([])
        order = sorted(range(m), key=lambda j: (abs(Cs[j]), j))
        J = []; e = lambda j: [F(int(i == j)) for i in range(m)]
        for j in order:
            if not in_span(e(j), Rb + [e(k) for k in J]): J.append(j)
        assert len(J) == m - len(Rb)
        if Rb: stats["relpaths"] += 1
        # express discarded via earlier retained: e_j = sum q_k e_k + rel
        Zs = F(x0)
        for j in range(m):
            if j in J: Zs += U[j] * Cs[j]; continue
            earlier = [k for k in J if order.index(k) < order.index(j)]
            gens = [e(k) for k in earlier] + Rb
            coef = express(e(j), gens)
            q = coef[:len(earlier)]
            assert Cs[j] == sum(qq * Cs[k] for qq, k in zip(q, earlier))
            for qq, k in zip(q, earlier):
                assert abs(Cs[k]) <= abs(Cs[j]); Zs += U[j] * qq * Cs[k]
                assert abs(U[j] * Cs[k]) <= abs(U[j] * Cs[j]) or Cs[j] == 0
                stats["subst_term"] += 1
        assert Zs == Z; stats["subst"] += 1
print(stats)
