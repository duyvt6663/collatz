"""Audit N2442, section 3: a NON-VACUOUS small-width analogue of the two counting arguments.
With the draft's constants the theorem is vacuous below b ~ 6e4, so here the height control (4)
is imposed by hand with a small tolerance Lp in place of L:
   G_i = { x : h_j <= b and |h_j - d j| <= Lp for all j <= i }      ("good, still under consideration")
Section 3 then asserts, for every date i (the proofs use nothing else):
  (A) x in G_i  =>  x_i < (1+i/3) 2^{b-di+Lp}
  (B) #{x in G_i : J_i(q_i,x_i) < 2^{di-Lp-s}} <= (i+1)(1+i/3) 2^{b-s}
  (C) for every y:  #{x in G_i : x_i = y} <= U_i := (i+1)(1+(i/3) 2^{di+Lp})
  (D) #{x : N_i(x_i) > 2 U_i} <= 2 #(complement of G_i)
All four are checked exhaustively for every start and every date i <= 5b."""
import sys, math
from collections import Counter
ALPHA = math.log2(3); D = 1 - ALPHA/2

def run(b, Lp, svals=(0, 1, 2)):
    Y = 1 << b
    IMAX = 5*b
    xs = list(range(1, Y))
    v = xs[:]                      # current values
    q = [0]*len(xs)
    ok = [True]*len(xs)            # membership in G_i
    worstA = -1e9; worstB = 0.0; worstC = 0.0; worstD = 0.0
    nontrivC = 0; nontrivD = 0; minU_over_Y = 1e9
    for i in range(0, IMAX+1):
        # update membership with date i
        for t in range(len(xs)):
            if ok[t]:
                h = i - ALPHA*q[t]
                if h > b or abs(h - D*i) > Lp:
                    ok[t] = False
        J = Counter(zip(q, v)); N = Counter(v)
        # (A)
        lim = math.log2(1 + i/3) + b - D*i + Lp
        for t in range(len(xs)):
            if ok[t]:
                worstA = max(worstA, math.log2(v[t]) - lim)
        # (B)
        for s in svals:
            thr = 2.0**(D*i - Lp - s)
            cnt = sum(1 for t in range(len(xs)) if ok[t] and J[(q[t], v[t])] < thr)
            worstB = max(worstB, cnt/((i+1)*(1+i/3)*2.0**(b-s)))
        # (C)
        U = (i+1)*(1 + (i/3)*2.0**(D*i+Lp))
        goodN = Counter(v[t] for t in range(len(xs)) if ok[t])
        if goodN:
            mg = max(goodN.values())
            worstC = max(worstC, mg/U)
        if U < Y: nontrivC += 1
        minU_over_Y = min(minU_over_Y, U/Y)
        # (D)
        big = sum(m for y, m in N.items() if m > 2*U)
        nbad = len(xs) - sum(ok)
        assert big <= 2*nbad, ("(D) fails", b, Lp, i, big, nbad)
        if big: nontrivD += 1; worstD = max(worstD, big/(2*nbad))
        # advance
        for t in range(len(xs)):
            z = v[t]
            if z & 1:
                q[t] += 1; v[t] = (3*z+1) >> 1
            else:
                v[t] = z >> 1
    assert worstA < 0 and worstB <= 1 and worstC <= 1
    print("b=%d Lp=%.1f: (A) max log2 slack %.3f (<0)  (B) max count/bound %.4f  (C) max good-at-y/U %.4f "
          "[U<Y at %d of %d dates]  (D) held at all dates; dates with some N_i(y)>2U: %d, max big/(2*bad) = %.4f ; "
          "|G_i| at last date: %d of %d"
          % (b, Lp, worstA, worstB, worstC, nontrivC, IMAX+1, nontrivD, worstD, sum(ok), len(xs)))

for b in (12, 14, 16):
    for Lp in (1.5, 3.0, 5.0):
        run(b, Lp)
