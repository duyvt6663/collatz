#!/usr/bin/env python3
"""Independent re-enumeration of W121's lists D, E, R on ACTUAL integers (not residues),
plus a direct test of the R rule (alternative ending of W120) and of W120's table,
for the Collatz map (e=+1) and the 3n-1 mirror (e=-1).

Usage: python3 lists_int.py [1|-1]
"""
import sys, random
sys.setrecursionlimit(10000)
E_SIGN = int(sys.argv[1]) if len(sys.argv) > 1 else 1
random.seed(12345 + E_SIGN)

def T(x):
    return (3 * x + E_SIGN) // 2 if x % 2 else x // 2

def bits_of_gaps(gaps):
    b = []
    for g in gaps:
        b += [1] + [0] * (g - 1)
    return b

def seed_for(bits, c):
    """odd x0 with given first len(bits) parities and x0 = c mod 3, made generic by a big random lift."""
    K = len(bits)
    x = 0
    for i in range(K):
        y = x
        for _ in range(i):
            y = T(y)
        if y % 2 != bits[i]:
            x += 1 << i
    M = 1 << K
    while x % 3 != c:
        x += M
    x += 3 * M * random.randrange(1 << 80, 1 << 81)
    # verify
    y = x
    for i in range(K):
        assert y % 2 == bits[i]
        y = T(y)
    return x

def orbit(x, n):
    out = [x]
    for _ in range(n):
        out.append(T(out[-1]))
    return out

def reach(Y, n, need):
    """Is there a positive start z with T^n'(z)=Y for some n'<=n using >= need odd inputs?
    Searched on actual integers: reverse gap b = (b-1) doublings then one odd predecessor."""
    if need <= 0:
        return True
    if n < need or Y % 3 == 0:
        return False
    for b in range(1, n - need + 2):
        num = (Y << b) - E_SIGN
        if num % 3:
            continue
        z = num // 3
        if z <= 0:
            continue
        if reach(z, n - b, need - 1):
            return True
    return False

def beaten(xs, s, t):
    """Is the actual start xs[s] beaten to xs[t] in t-s steps?"""
    actual = sum(v % 2 for v in xs[s:t])
    return reach(xs[t], t - s, actual + 1)

def all_suffix_starts_survive(gaps, c, extra_bits=()):
    """Build an actual seed for gaps (+extra bits) and test every gap start against the final value."""
    bits = bits_of_gaps(gaps) + list(extra_bits)
    x0 = seed_for(bits + [1], c) if not extra_bits else seed_for(bits, c)
    n = len(bits)
    xs = orbit(x0, n)
    starts = [i for i, b in enumerate(bits_of_gaps(gaps)) if b == 1]
    return all(not beaten(xs, s, n) for s in starts), xs

# ---- D: every contiguous subword survives (built by extension, every suffix re-tested directly) ----
D_pairs = set()
frontier = [(c, ()) for c in range(3)]
maxL = 0
max_rejected = 0
while frontier:
    nxt = []
    for c, w in frontier:
        for g in (2, 3, 4):
            u = w + (g,)
            ok, _ = all_suffix_starts_survive(u, c)
            if ok:
                nxt.append((c, u))
                D_pairs.add((c, u))
                maxL = max(maxL, sum(u))
            else:
                max_rejected = max(max_rejected, sum(u))
    frontier = nxt
D = {w for c, w in D_pairs} | {()}
print("sign", E_SIGN, "D words", len(D), "max L", maxL, "max L of a rejected extension", max_rejected)

# also confirm: a gap >= 5 is always beaten within 5 steps (any residue), and 3|u gap>=3 within 3
for c in range(3):
    for g in range(3, 9):
        bits = [1] + [0] * (g - 1) + [1]
        for _ in range(20):
            x0 = seed_for(bits, c)
            xs = orbit(x0, g)
            if g >= 5 or c == 0 or (E_SIGN == 1 and c == 2) or (E_SIGN == -1 and c == 1):
                hit = any(beaten(xs, 0, t) for t in range(1, min(g, 5) + 1))
                assert hit, (c, g, x0)
print("gap >=5 (all residues), long gap at bad residue: always beaten within 5 steps")

# ---- E: runs between two 1s (start residue 2 for +1; mirror residue 1), suffix starts survive through the closing 1 ----
c_after_odd = 2 if E_SIGN == 1 else 1
Ew = {()}
for c, w in D_pairs:
    if c != c_after_odd:
        continue
    bits = bits_of_gaps(w) + [1, 1]       # closing gap 1: y odd, next odd
    x0 = seed_for(bits, c)
    n = len(bits) - 1
    xs = orbit(x0, n)
    starts = [i for i, b in enumerate(bits_of_gaps(w)) if b == 1]
    if all(not beaten(xs, s, n) for s in starts):
        Ew.add(w)
print("E words", len(Ew), "max L", max(map(sum, Ew)))

# ---- R by its definition, on actual integers: 3y+2 (mirror 3y-2) reachable in L(v) steps with |v|+2 odd ----
Rw = {()}
alt = lambda y: 3 * y + 2 * E_SIGN
for w in Ew:
    if not w:
        continue
    bits = bits_of_gaps(w) + [1]
    x0 = seed_for(bits, c_after_odd)
    n = len(bits) - 1
    xs = orbit(x0, n)
    y = xs[n]
    starts = [i for i, b in enumerate(bits_of_gaps(w)) if b == 1]
    k = [sum(bits_of_gaps(w)[s:]) for s in starts]  # odd count of suffix
    if not any(reach(alt(y), n - s, sum(bits_of_gaps(w)[s:]) + 2) for s in starts):
        Rw.add(w)
print("R words", len(Rw), "max L", max(map(sum, Rw)))

# ---- Direct test of the R rule: for w in E\R and every j=1..7, the actual path w 1^j 2 (+1 step) has a
# beaten suffix start within L(v)+j+3 <= 52 steps.  For w in R, count how often a direct mark occurs anyway.
fails = 0
killed_R = 0
checked = 0
for w in sorted(Ew - Rw):
    for j in range(1, 8):
        for nb in (0, 1):
            bits = bits_of_gaps(w) + [1] * j + [1, 0] + [1, nb]
            x0 = seed_for(bits, c_after_odd)
            n = len(bits) - 1          # endpoint: one step after the 2-gap's end
            xs = orbit(x0, n)
            assert xs[n - 3] % 2 == 1 and xs[n - 2] % 4 == 2  # a = 2 mod 4
            starts = [i for i, b in enumerate(bits_of_gaps(w)) if b == 1]
            assert n - starts[0] <= 52
            checked += 1
            if not any(beaten(xs, s, n) for s in starts):
                fails += 1
print("E\\R words", len(Ew - Rw), "cases", checked, "without a mark at a start of w:", fails)
for w in sorted(Rw):
    if not w:
        continue
    for j in (1, 7):
        bits = bits_of_gaps(w) + [1] * j + [1, 0] + [1, 0]
        x0 = seed_for(bits, c_after_odd)
        n = len(bits) - 1
        xs = orbit(x0, n)
        starts = [i for i, b in enumerate(bits_of_gaps(w)) if b == 1]
        killed_R += any(beaten(xs, s, n) for s in starts)
print("R words still directly beaten in some (j in {1,7}) context:", killed_R)

# ---- Precision of the residue method: two different random lifts must give the same verdicts ----
# (done implicitly: every seed above is a fresh random lift; now repeat D survival on new lifts)
mism = 0
for c, w in list(D_pairs)[:400]:
    ok, _ = all_suffix_starts_survive(w, c)
    mism += (not ok)
print("D re-test on fresh lifts, mismatches:", mism)

# ---- compare with author's lists (residue method) ----
def residue(w, c):
    m = 3 ** (len(w) + 1)
    for g in w:
        c = (3 * c + E_SIGN) * pow(2 ** g, -1, m) % m
    return c
def can(y, n, k):
    if k == 0: return True
    if y % 3 == 0: return False
    return any(can(((y << b) - E_SIGN) // 3, n - b, k - 1)
               for b in range(1, n - k + 2) if ((y << b) - E_SIGN) % 3 == 0)
def survives(w, c):
    return not can(residue(w, c), sum(w), len(w) + 1)
level = {(c, ()) for c in range(3)}
aD, aE, aR = {()}, {()}, {()}
suf_res = (lambda g: 1 + g % 2) if E_SIGN == 1 else (lambda g: 2 - g % 2)
while level:
    nxt = set()
    for c, w in level:
        if w:
            aD.add(w)
            if c == c_after_odd:
                sfx = [(w[j:], c_after_odd if j == 0 else suf_res(w[j - 1])) for j in range(len(w))]
                if all(survives(v + (1,), a) for v, a in sfx):
                    aE.add(w)
                    if not any(can(3 * residue(v, a) + 2 * E_SIGN, sum(v), len(v) + 2) for v, a in sfx):
                        aR.add(w)
        for g in (2, 3, 4):
            u = w + (g,)
            if (suf_res(u[0]), u[1:]) in level and survives(u, c):
                nxt.add((c, u))
    level = nxt
print("residue-method lists for this sign:", len(aD), len(aE), len(aR))
print("integer lists equal residue lists:", D == aD, Ew == aE, Rw == aR)
import pickle
pickle.dump((sorted(D), sorted(Ew), sorted(Rw), sorted(D_pairs)), open(f"lists_{'plus' if E_SIGN==1 else 'minus'}.pkl", "wb"))
