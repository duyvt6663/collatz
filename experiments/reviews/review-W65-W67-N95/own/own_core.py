"""Reviewer's own helpers (independent of regions65.py / interleave67.py).

Convention (W65): v = u + 1, letters e_i in {0,1}, A = 1, B = 0, and 8 v_{i+1} = 9 v_i - e_i.
R_n = least nonnegative v_0 (mod 8^n) whose first n steps are integral with the given letters.
Lifting: 9 = 1 (mod 8), so the next base-8 digit h of R is (e_k - v_k) mod 8, where v_k is the
current state; adding 8^k h to R adds 9^k h to v_k.
"""
import math

def residues(e, every=False):
    """Return R_n (and optionally all R_1..R_n) by digit lifting."""
    R = 0; w = 0; P8 = 1; P9 = 1; out = []
    for x in e:
        h = (x - w) % 8
        w += P9 * h; R += P8 * h
        assert (9 * w - x) % 8 == 0
        w = (9 * w - x) // 8
        P8 *= 8; P9 *= 9
        if every: out.append(R)
    return (R, out) if every else R

def orbit(v0, e):
    """Replay 8 v' = 9 v - e from v0; return the states v_0..v_n (asserts integrality)."""
    v = [v0]
    for x in e:
        assert (9 * v[-1] - x) % 8 == 0
        v.append((9 * v[-1] - x) // 8)
    return v

def cover(marks, K):
    """Optimal cover of the marked indices by at most K half-open intervals: own implementation
    (sort internal gaps, drop the K-1 largest).  Returns the list of intervals."""
    pos = [i for i, x in enumerate(marks) if x]
    if not pos:
        return []
    gaps = sorted(((pos[j + 1] - pos[j] - 1, j) for j in range(len(pos) - 1) if pos[j + 1] - pos[j] > 1), reverse=True)
    cut = sorted(j for _, j in gaps[:K - 1])
    out = []; start = pos[0]
    for j in cut:
        out.append((start, pos[j] + 1)); start = pos[j + 1]
    out.append((start, pos[-1] + 1))
    return out

def cost(marks, K):
    return sum(b - a for a, b in cover(marks, K))

def Dnum(w):
    """D(w) = sum w_j 8^j 9^(l-1-j), Horner form (independent of numerator())."""
    s = 0
    for j, x in enumerate(w):
        s = 9 * s + x * 8 ** j
    return s

def coprime6(x):
    """Part of |x| coprime to 6 (x != 0).  Callers pass the small factor D_j, not X_j."""
    x = abs(x)
    x >>= (x & -x).bit_length() - 1
    while x % 3 == 0: x //= 3
    return x

def log9(x):
    return math.log(x) / math.log(9) if x > 0 else float('-inf')

def log8(x):
    return math.log(x) / math.log(8) if x > 0 else float('-inf')

L98 = math.log(8) / math.log(9)

def burst_word(n, clustered, seed=65, bits=None):
    """W65 schedule written from the prose (not from regions65.tail): groups ABUB = 1,0,U,0;
    U = A (1) before group 64; for q >= 6 the range [2^q, 2^(q+1)) has 64 cells of 2^(q-6)
    groups and the first min(2^(q-6), ceil(q^2/64)) groups of each cell are free."""
    import random
    rng = random.Random(seed)
    e = []; free_groups = []
    for g in range(n // 4):
        free = False
        if g >= 64:
            q = g.bit_length() - 1
            cell = 1 << (q - 6)
            k = min(cell, -(-q * q // 64))
            free = (g - (1 << q)) % cell < k if clustered else True
        u = 1
        if free:
            u = rng.getrandbits(1) if bits is None else bits(g)
            free_groups.append(g)
        e += [1, 0, u, 0]
    return e, free_groups

def stage67(a):
    """W67 stage from the prose: frames 1,0,[a|i],0,1,0,[b does not divide i],0 with b = a+1."""
    b = a + 1; e = []
    for i in range(a * b):
        e += [1, 0, 1 if i % a == 0 else 0, 0, 1, 0, 0 if i % b == 0 else 1, 0]
    return e

def collatz_check(e, x, plus=True):
    """Replay the actual Collatz shortcut T(x) = (3x +- 1)/2 (odd), x/2 (even) on x and check
    the letter blocks: A = 110, B = 101 (parities of three consecutive inputs).  For 3n+1 the
    letter A is e = 1; the caller passes the block letters as 'A'/'B'."""
    s = 1 if plus else -1
    for L in e:
        want = (1, 1, 0) if L == 'A' else (1, 0, 1)
        for par in want:
            if x % 2 != par: return False
            x = (3 * x + s) // 2 if par else x // 2
    return x % 2 == 1
