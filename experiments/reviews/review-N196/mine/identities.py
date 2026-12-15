#!/usr/bin/env python3
"""Independent exact checks of N196's elementary steps (referee review-N196).
1. Identity (3) and partial sums (4) on paths built from ordinary slots and short powers, both signs, several d.
2. A length-n parity window determines y mod 2^n (odd d), so distinct small states have distinct windows.
3. Growth bounds |T y|+d <= 3/2(|y|+d) and |y|+d <= 2(|T y|+d).
4. The horizon arithmetic of assertion 3 (J > 1+B+aC+(a-1)C^2; B=1,C=10 -> 77).
Exact integers / Fractions only, except logs for reporting."""
import random, math
from fractions import Fraction as Fr
random.seed(196)
A = math.log2(3)

def step(y, d):
    return y // 2 if y % 2 == 0 else (3 * y + d) // 2

def affine(word, d):
    """traversing word maps y -> (3^a y + D)/2^l ; return (a, D, l)"""
    a, num = 0, Fr(0)
    for b in word:
        num = num / 2 if b == 0 else (3 * num + d) / 2
        a += b
    l = len(word)
    D = num * 2 ** l
    assert D.denominator == 1
    return a, int(D), l

def realize(word, d):
    """least nonnegative x with parity word 'word' under the d-map"""
    x = 0
    for i in range(len(word)):
        y = x
        for j in range(i):
            y = step(y, d)
        if y % 2 != word[i]:
            x += 1 << i
    return x

def rword(n):
    return [random.randint(0, 1) for _ in range(n)]

def check_identity(trials=300):
    worst_rel = 0.0; worst_bound_ratio = 0.0; n_cuts = 0; n_ok = 0
    for t in range(trials):
        d = random.choice([1, 3, 5, 7, 9, 15])
        sign = random.choice([1, -1])
        slots = [rword(random.randint(8, 40)) for _ in range(random.randint(1, 3))]
        shorts = []
        while len(shorts) < random.randint(1, 3):
            w = rword(random.randint(1, 5))
            if any(w): shorts.append(w)
        pieces = []
        for _ in range(random.randint(3, 8)):
            if random.random() < 0.5:
                pieces.append(('o', random.randrange(len(slots)), 1))
            else:
                pieces.append(('p', random.randrange(len(shorts)), random.randint(1, 25)))
        word = []
        for kind, i, r in pieces:
            word += (slots[i] if kind == 'o' else shorts[i] * r)
        m = len(word)
        x = realize(word, d)
        y0 = x + sign * (1 << m) * random.randint(1 << 40, 1 << 60)
        ys = [y0]
        for j in range(m):
            assert ys[-1] % 2 == word[j]
            ys.append(step(ys[-1], d))
        acount = [0]
        for b in word: acount.append(acount[-1] + b)
        R = lambda j: Fr(2 ** j, 3 ** acount[j])
        Delta = 1
        sfix = []
        for w in shorts:
            a, D, l = affine(w, d)
            Delta *= (2 ** l - 3 ** a)
            sfix.append(Fr(D, 2 ** l - 3 ** a))
        bslot = [affine(w, d)[1] * Delta for w in slots]
        bshort = [s * Delta for s in sfix]
        assert all(Fr(b).denominator == 1 for b in bshort)
        # terms (date, value) ; cuts recorded with exact expected partial sums
        terms = []; j = 0; expected = []
        for kind, i, r in pieces:
            if kind == 'o':
                a, D, l = affine(slots[i], d)
                terms.append((j, R(j) * Fr(bslot[i], 3 ** a)))
                j += l
                expected.append((j, Delta * R(j) * ys[j]))  # cut after the whole piece
            else:
                w = shorts[i]; l = len(w)
                terms.append((j, -bshort[i] * R(j)))
                for turn in range(1, r):  # cuts strictly inside the power
                    jj = j + turn * l
                    expected.append((jj - 0.5, Delta * R(jj) * (ys[jj] - sfix[i])))
                j += r * l
                terms.append((j, bshort[i] * R(j)))
                expected.append((j + 0.5, Delta * R(j) * ys[j]))
        assert j == m
        Z = Delta * R(m) * ys[m]
        rhs = Delta * y0 + sum(v for _, v in terms)
        assert Z == rhs, 'identity (3) fails'
        starts = {dt for dt, _ in terms}
        for cut, exp in expected:
            # exact comparison only where no other term shares the boundary date
            if cut >= m or math.floor(cut) in starts and cut != math.floor(cut): continue
            part = Delta * y0 + sum(v for dt, v in terms if dt < cut)
            n_cuts += 1
            if part == exp: n_ok += 1
        hmin = min(abs(v) for v in ys)
        for c2 in range(0, 2 * m):
            cut = c2 / 2 + 0.25  # every nonintegral cut position (between and inside dates)
            part = Delta * y0 + sum(v for dt, v in terms if dt < cut)
            rel = float(abs(part / (Delta * y0) - 1))
            bound = m * d / (3 * hmin) * 1.01 + max([abs(float(s)) for s in sfix] + [0]) / hmin * 1.01
            worst_rel = max(worst_rel, rel)
            worst_bound_ratio = max(worst_bound_ratio, rel / bound if bound else 0)
        # slot cost: log2|Delta D| <= a l + log2 d + log2|Delta|
        for w, b in zip(slots, bslot):
            if b: assert math.log2(abs(b)) <= A * len(w) + math.log2(d) + math.log2(abs(Delta)) + 1e-9
    return n_cuts, n_ok, worst_rel, worst_bound_ratio

def check_windows():
    bad = 0; cases = 0
    for d in (1, 3, 5, 7, 9, 11):
        for n in range(1, 13):
            seen = {}
            for y in range(-(1 << n), 1 << n):  # two full periods, both signs
                w = []; z = y
                for _ in range(n):
                    w.append(z & 1); z = step(z, d)
                key = tuple(w); r = y % (1 << n)
                if key in seen and seen[key] != r: bad += 1
                seen.setdefault(key, r); cases += 1
            if len(seen) != (1 << n): bad += 1
    return cases, bad

def check_growth():
    bad = 0; cases = 0
    for d in (1, 3, 5, 7, 9):
        for y in range(-100000, 100001):
            ty = step(y, d)
            cases += 1
            if 2 * (abs(ty) + d) > 3 * (abs(y) + d): bad += 1
            if abs(y) + d > 2 * (abs(ty) + d): bad += 1
    return cases, bad

def horizon():
    f = A - 1; lam = A / f
    worst = -1e9; out = []
    for B in (0, 1, 1.5, 2, 3, 5):
        for Ci in range(4, 161):
            C = Ci / 4
            claim = B + A * C + f * C * C
            best = B + A * C  # no low date
            for I in (0, 1):
                for F in (0, 1):
                    rem = C - I - F / f
                    if rem < -1e-12: continue
                    Mmax = rem / lam
                    for M in (0, math.floor(Mmax + 1e-12), Mmax):  # integer and relaxed
                        if M < 0 or M > Mmax + 1e-12: continue
                        v = C + I * (B + A * C - 1) + F * (A * C - 1 / f) + M * (A * C - lam)
                        best = max(best, v)
            worst = max(worst, best - claim)
    B, C = 1, 10
    thr = 1 + B + A * C + f * C * C
    # integer-M optimum for B=1, C=10
    bestint = B + A * C
    for I in (0, 1):
        for F in (0, 1):
            rem = C - I - F / f
            if rem < 0: continue
            for M in range(0, math.floor(rem / lam) + 1):
                bestint = max(bestint, C + I * (B + A * C - 1) + F * (A * C - 1 / f) + M * (A * C - lam))
    return worst, thr, math.floor(thr) + 1, bestint + 1, math.floor(bestint + 1) + 1

if __name__ == '__main__':
    n_cuts, n_ok, wr, wb = check_identity()
    print(f'identity (3): 300 random paths (d in 1..15, both signs, 1-3 slots, 1-3 short words, up to 8 pieces): all exact')
    print(f'partial sums (4): {n_ok}/{n_cuts} cuts equal Delta*R_j*y_j (or Delta*R_j*(y_j-s) inside a power) exactly; '
          f'max relative deviation from Delta*y0 = {wr:.3e}; max ratio to predicted bound = {wb:.3f}')
    c, b = check_windows(); print(f'window -> residue mod 2^n bijection: {c} (y,d,n) cases, {b} failures')
    c, b = check_growth(); print(f'growth bounds: {c} cases, {b} failures')
    worst, thr, J, Jint_thr, Jint = horizon()
    print(f'horizon: max over grid of [LP optimum - (B+aC+fC^2)] = {worst:.3e} (<= 0 means the displayed bound holds)')
    print(f'B=1,C=10: 1+B+aC+(a-1)C^2 = {thr:.6f}, least integer J = {J}; with integer M the optimum gives J-1 <= {Jint_thr-1:.4f}, J = {Jint}')
