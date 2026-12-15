"""Adversarial test of W130 (both finite criteria) and W131 (peak alternative) on the smallest seeds.

Every parity word of length n is the prefix of exactly one residue class x mod 2^n.  We walk the
tree of words whose weighted sequence c_i = q^(-A_i) has linear complexity L <= R (pruning is valid:
L never decreases along a word), carrying the smallest positive seed x of the class.  Small seeds are
exactly where the size hypotheses of W130/W131 are easiest to meet, so this is the hardest test.

Maps: (q, s) = (3, +1) Collatz, (3, -1) mirror, (5, +1).  Constants (alpha = 4 for q = 3, 8 for q = 5):
  W130 '12^r' version:  L(L+1)/2 <= n and 2^n > (alpha x + 1) K^L, K = 12 (q=3) / 20 (q=5)
                        => orbit periodic from date L-1 with period <= 2^(L-1)
  W130 main version:    L(L+1)/2 <= n and 2^n > alpha (x+1) (2q)^l B, l = 2L, B = (l+1)^2 q^l
                        => orbit eventually periodic with period <= 2^(L-1)
  W131 alternative:     2^n > alpha (x+1) (2q)^l B   =>   max_{i<=n} (x_i + 1) <= q^l B
(the q = 5 constants are our own re-derivation of the same proofs, see the report).
Linear complexity is tracked by Massey's algorithm mod p = 2^61 - 1 and re-checked exactly (over Q)
at every node where a criterion fires.
"""
import sys, time, math
from fractions import Fraction as Fr

P = (1 << 61) - 1

def T(x, q, s):
    return (q * x + s) >> 1 if x & 1 else x >> 1

class BM:
    __slots__ = ("C", "B", "L", "m", "b", "s")
    def __init__(self):
        self.C, self.B, self.L, self.m, self.b, self.s = [1], [1], 0, 1, 1, []
    def copy(self):
        o = BM.__new__(BM)
        o.C, o.B, o.L, o.m, o.b, o.s = self.C[:], self.B[:], self.L, self.m, self.b, self.s[:]
        return o
    def push(self, v):
        self.s.append(v); n = len(self.s) - 1
        d = (v + sum(self.C[i] * self.s[n - i] for i in range(1, self.L + 1))) % P
        if d == 0:
            self.m += 1; return
        coef = d * pow(self.b, P - 2, P) % P
        newC = self.C + [0] * max(0, len(self.B) + self.m - len(self.C))
        for i, bi in enumerate(self.B):
            newC[i + self.m] = (newC[i + self.m] - coef * bi) % P
        if 2 * self.L <= n:
            self.L, self.B, self.b, self.m = n + 1 - self.L, self.C, d, 1
        else:
            self.m += 1
        self.C = newC

def exact_L(bits, q):
    seq = [Fr(1)]
    for b in bits:
        seq.append(seq[-1] / q if b else seq[-1])
    C, B = [Fr(1)], [Fr(1)]; L, m, bb = 0, 1, Fr(1)
    for n, sn in enumerate(seq):
        d = sn + sum(C[i] * seq[n - i] for i in range(1, L + 1))
        if d == 0:
            m += 1; continue
        Tt = C[:]; coef = d / bb
        C = C + [Fr(0)] * max(0, len(B) + m - len(C))
        for i, bi in enumerate(B):
            C[i + m] -= coef * bi
        if 2 * L <= n:
            L, B, bb, m = n + 1 - L, Tt, d, 1
        else:
            m += 1
    return L

def periodic_from(x, date, q, s, maxper):
    y = x
    for _ in range(date):
        y = T(y, q, s)
    z = y
    for k in range(1, maxper + 1):
        z = T(z, q, s)
        if z == y:
            return True
    return False

def eventually_periodic_period(x, q, s, steps=200000, cap=1 << 400):
    seen = {}; y = x
    for i in range(steps):
        if y in seen:
            return i - seen[y]
        seen[y] = i; y = T(y, q, s)
        if y > cap:
            return None
    return None

def run(q, s, R, NMAX):
    alpha, K = (4, 12) if q == 3 else (8, 20)
    invq = pow(q, P - 2, P)
    st = BM(); st.push(1)
    stack = [(0, st, 0, 0, 0, ())]   # depth n, BM state, residue r, T^n(r), odd count a, bits
    nodes = fired12 = firedmain = firedW131 = 0
    worst12 = (-1e9, None); worstW131 = (-1e9, None)
    while stack:
        n, st, r, Tn, a, bits = stack.pop()
        nodes += 1
        L = st.L
        x = r if r > 0 else (1 << n)
        if n >= 1 and L >= 1:
            l = 2 * L; B = (l + 1) ** 2 * q ** l
            big = (1 << n) > alpha * (x + 1) * (2 * q) ** l * B
            if L * (L + 1) // 2 <= n:
                if (1 << n) > (alpha * x + 1) * K ** L:
                    fired12 += 1
                    assert exact_L(bits, q) == L
                    assert periodic_from(x, L - 1, q, s, 1 << (L - 1)), ("12^r", q, s, n, L, x)
                elif not periodic_from(x, L - 1, q, s, 1 << (L - 1)):
                    kap = (n - math.log2(alpha * x + 1)) / L
                    if kap > worst12[0]:
                        worst12 = (kap, (n, L, x))
                if big:
                    firedmain += 1
                    per = eventually_periodic_period(x, q, s)
                    assert per is not None and per <= 1 << (L - 1), ("main", q, s, n, L, x)
            if big:
                firedW131 += 1
                assert exact_L(bits, q) == L
                y, H = x, x
                for _ in range(n):
                    y = T(y, q, s); H = max(H, y)
                assert H + 1 <= q ** l * B, ("W131", q, s, n, L, x, H)
                ratio = math.log2(H + 1) / math.log2(q ** l * B)
                if ratio > worstW131[0]:
                    worstW131 = (ratio, (n, L, x, H))
        if n == NMAX:
            continue
        for b in (0, 1):
            if (Tn & 1) == b:
                r2, T2 = r, Tn
            else:
                r2, T2 = r + (1 << n), Tn + q ** a     # T^n(r + 2^n) = T^n(r) + q^a
            st2 = st.copy() if b == 0 else st
            st2.push(pow(invq, a + b, P))
            if st2.L > R:
                continue
            stack.append((n + 1, st2, r2, T(T2, q, s), a + b, bits + (b,)))
    return nodes, fired12, firedmain, firedW131, worst12, worstW131

if __name__ == "__main__":
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 120
    maps = ((3, 1), (3, -1), (5, 1))
    if len(sys.argv) > 3:
        maps = (tuple(int(t) for t in sys.argv[3].split(',')),)
    for q, s in maps:
        t0 = time.time()
        nodes, f12, fm, f131, w12, w131 = run(q, s, R, NMAX)
        Kc = 12 if q == 3 else 20
        print(f"{q}x{'+' if s > 0 else '-'}1: words with order <= {R}, length <= {NMAX}: {nodes} nodes, {time.time()-t0:.0f}s")
        print(f"   W130 12^r criterion fired {f12} times, main criterion {fm} times, W131 alternative {f131} times: all conclusions hold")
        print(f"   largest (n - log2(alpha x+1))/L on a non-periodic node with L(L+1)/2 <= n: {w12[0]:.3f} at (n,L,x)={w12[1]} "
              f"(theorem allows at most log2 {Kc} = {math.log2(Kc):.3f})")
        print(f"   largest log2(peak+1)/log2(q^l B) when W131's first alternative fails: {w131[0]:.3f} at {w131[1]}")
