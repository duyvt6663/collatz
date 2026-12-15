#!/usr/bin/env python3
"""Does W248's restriction (at most one bounded-coefficient relation among stretch constants) bite on N326-type
words? Build N326's rotation word (h1=25/21, bit 1 iff h<2, h -> 3^t h/2) with random offer replacements
01101011 -> 11010101, cut it into m stretches of b bits, and count bounded integer relations among the C_j."""
import itertools, random
from fractions import Fraction as Fr
random.seed(326)
A, B = Fr(586, 225), Fr(590, 225)
def word(n, p_replace):
    h = Fr(25, 21); w = ""; offers = []
    for i in range(n + 8):
        if A <= h < B: offers.append(i)
        if h < 2: w += "1"; h = h * 3 / 2
        else: w += "0"; h = h / 2
    w = list(w); last = -99
    for i in offers:
        if i - last >= 8 and random.random() < p_replace and "".join(w[i:i+8]) == "01101011":
            w[i:i+8] = list("11010101"); last = i
    return "".join(w[:n])
def C(bits):
    c = 0
    for i, t in enumerate(bits): c = 3**t * c + t * 2**i
    return c
def dimR(Cs, K):
    basis = []; piv = []
    for v in itertools.product(range(-K, K+1), repeat=len(Cs)):
        if not any(v) or sum(a*c for a, c in zip(v, Cs)): continue
        r = [Fr(a) for a in v]
        for bb, p in zip(basis, piv):
            if r[p]: c = r[p]; r = [x - c*y for x, y in zip(r, bb)]
        nz = [i for i, x in enumerate(r) if x]
        if nz:
            p = nz[0]; c = r[p]; basis.append([x/c for x in r]); piv.append(p); FOUND.append(v)
    return len(basis)
FOUND = []
for (m, K) in ((10, 1), (6, 3)):
    for b in (20, 40, 60):
        res = []
        for trial in range(5):
            w = [int(ch) for ch in word(m*b, 0.5 if trial else 0.0)]
            Cs = [C(w[j*b:(j+1)*b]) for j in range(m)]
            d = dimR(Cs, K); res.append(d)
            if d and trial == 0:
                eq = [(i, j) for i in range(m) for j in range(i+1, m) if Cs[i] == Cs[j]]
                wd = [(i, j) for i in range(m) for j in range(i+1, m) if w[i*b:(i+1)*b] == w[j*b:(j+1)*b]]
                print("   relation example m=%d b=%d: equal C pairs %s, equal word pairs %s, a relation vector %s, C=%s" % (m, b, eq, wd, FOUND[-1], Cs))
        print("m=%d K=%d b=%d: dim R over 5 words (first = pure rotation) = %s" % (m, K, b, res))
