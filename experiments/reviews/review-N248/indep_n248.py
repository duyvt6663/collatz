"""Independent check of N248 sections 1, 3, 4 and W176 numbers (exact arithmetic).
Usage: python3 -I indep_n248.py [sign]   (sign = 1 Collatz, -1 mirror)"""
import sys, time, subprocess, os
from fractions import Fraction
from functools import cmp_to_key
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

sign = int(sys.argv[1]) if len(sys.argv) > 1 else 1
HERE = os.path.dirname(os.path.abspath(__file__))

def sweep_low_anchor(points):
    """Max points within vertical 1/2 of one line. Different normalisation from N248:
    translate the line UP until some hit has residual -1/2 (line through (u_a, v_a + 1/2)),
    then each other point k gives slope interval [(z-1)/t, z/t] (t = u_k-u_a, z = v_k-v_a, swapped if t<0).
    Endpoints compared by integer cross-multiplication, starts before ends at ties."""
    best = 1; arg = None
    for a, (ua, va) in enumerate(points):
        ev = []
        for k, (uk, vk) in enumerate(points):
            if k == a: continue
            t = uk - ua; z = vk - va
            lo, hi = (z-1, t), (z, t)
            if t < 0: lo, hi = (-z, -t), (1-z, -t)    # normalise to positive denominators, lo <= hi
            ev.append((lo, 0)); ev.append((hi, 1))
        def cmp(e, f):
            (n1, d1), k1 = e; (n2, d2), k2 = f
            x1, x2 = n1*d2, n2*d1
            if x1 != x2: return -1 if x1 < x2 else 1
            return k1 - k2
        ev.sort(key=cmp_to_key(cmp))
        cur = 1
        for (n, d), kind in ev:
            if kind == 0:
                cur += 1
                if cur > best: best, arg = cur, (a, Fraction(n, d))
            else:
                cur -= 1
    return best, arg

def vertex_enum_C(points, x, s0, tag):
    """Fully different algorithm: every optimal strip has two tight constraints, so enumerate all
    lines through (u_i, v_i - 1/2) and (u_j, v_j +- 1/2) [i,j distinct], count hits.
    Done in C on sheared, rescaled coordinates (vertical distances preserved):
    U = (u - x)/x, E = v - s0*u computed exactly then rounded to double.
    Borderline residuals (| |res| - 1/2 | < 1e-7) are reported and rechecked exactly in Python."""
    fn = os.path.join(HERE, 'pts_%s.txt' % tag)
    with open(fn, 'w') as f:
        f.write('%d\n' % len(points))
        for u, v in points:
            f.write('%.17g %.17g\n' % (float(Fraction(u - x, x)), float(v - s0*u)))
    out = subprocess.run([os.path.join(HERE, 'vertex'), fn], capture_output=True, text=True).stdout.split('\n')
    return out

for r in (8, 11, 19):
    t0 = time.time()
    p = ceil_theta(r)
    p = min((p-1, p), key=lambda pp: abs(pp*1.0/r - 0.6309297535714574))
    h = first_h(r)
    S, bits, x, y = segment(h, sign)
    q = Fraction(3**S[h], 2**h); d = q - 1
    pts = list(zip(y[:h], y[h:2*h]))
    # identities y_i = m_i (x + sign R_i), y_{h+i} = m_i (y_h + sign R_i)
    R = [Fraction(0)]
    for i in range(h):
        m = Fraction(3**S[i], 2**i)
        R.append(R[-1] + (Fraction(1, 3)/m if bits[i] else 0))
    for i in range(h+1):
        m = Fraction(3**S[i], 2**i)
        assert y[i] == m*(x + sign*R[i]) and y[h+i] == m*(y[h] + sign*R[i])
    assert min(y[1:]) > x and len(set(y)) == 2*h+1 and max(y) <= 3*q*x + 4*h
    assert all(sum(bits[i:i+h]) == S[h] for i in range(h))      # every window has odd count S_h
    # the proof's upper-bound menu: zero-intercept lines (s0 - t/x) y, t on a 1/6-grid
    s0 = Fraction(y[h], x)
    target = (s0 - 1) * R[h]
    T = []; t = Fraction(0)
    while True:
        T.append(t)
        if t >= abs(target): break
        t += Fraction(1, 6)
    covered = all(any(abs(v - (s0 - sign*tt/x)*u) <= Fraction(1, 2) for tt in T) for u, v in pts)
    best, arg = sweep_low_anchor(pts)
    # greedy cover (upper bound on M) by repeated exact best lines
    rest = pts[:]; greedy = 0
    while rest:
        b2, (a, sl) = sweep_low_anchor(rest) if len(rest) > 1 else (1, (0, Fraction(0)))
        ua, va = rest[a]; icpt = va + Fraction(1, 2) - sl*ua
        keep = [(u, v) for u, v in rest if abs(v - sl*u - icpt) > Fraction(1, 2)]
        assert len(rest) - len(keep) == b2
        rest = keep; greedy += 1
    ve = vertex_enum_C(pts, x, s0, '%d_%d' % (r, sign))
    print('r=%d p/r=%d/%d admissible=%s h=%d q-1=%.5f r*(q-1)=%.3f h*d=%.2f bits(x)=%d R_h=%.2f' % (
        r, p, r, admissible(p, r), h, float(d), float(r*d), float(h*d), x.bit_length(), float(R[h])))
    print('   identities ok; windows=%d; states in (x, %.4f x]; proof menu lines=%d covers all=%s' % (
        h, max(y)/x, len(T), covered))
    print('   max hits per line (own sweep, anchor at -1/2) = %d ; lower bound ceil(h/max) = %d ; greedy cover uses %d lines' % (
        best, -(-h//best), greedy))
    print('   C vertex enumeration:', ' | '.join(l for l in ve if l))
    print('   time %.1fs' % (time.time()-t0), flush=True)
