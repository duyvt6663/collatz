#!/usr/bin/env python3
"""W249 checks that need the N326 block words (offer rule of W241/N326).
Block i covers input dates 1+520i .. 520(i+1); baseline pure height h (log_3 phase phi in [0,1)), bit 1 iff h<2,
offer iff 586/225 <= h < 590/225 at local date < 512; choice 0/1 = replace 01101011 -> 11010101 at 1st/2nd offer."""
import sys, math, itertools, json
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
getcontext().prec = 120
LN3 = Dm(3).ln()
def log3(x): return Dm(x).ln() / LN3 if not isinstance(x, Fr) else (Dm(x.numerator).ln() - Dm(x.denominator).ln()) / LN3
S1 = log3(2)                       # log_3 2
SIG = 520 * S1                     # sigma
TH = log3(Fr(25, 21))              # theta
CUT2, OA, OB = S1, log3(Fr(586, 225)), log3(Fr(590, 225))
fS1, fOA, fOB = float(S1), float(OA), float(OB)
def frac(x): return x - (x // 1)  # Decimal floor via //1 truncates toward zero; x>=0 here
def phase(i):
    v = TH - i * SIG
    return v - Dm(math.floor(v))
def A(i):
    v = i * SIG - TH
    return int(math.ceil(v))
def block(i):
    """returns (odd count, C0, C1, offers) for block i; float iteration from an exact start phase, with tie guard"""
    phi = phase(i); p = float(phi); bits = []; offers = []; mind = 1.0
    for t in range(520):
        for cut in (fS1, fOA, fOB): mind = min(mind, abs(p - cut))
        if fOA <= p < fOB and t < 512: offers.append(t)
        if p < fS1: bits.append(1); p += 1 - fS1
        else: bits.append(0); p -= fS1
    if mind < 1e-9: raise RuntimeError("near tie in block %d" % i)
    assert len(offers) >= 2, (i, offers)
    Cs = []
    for o in offers[:2]:
        w = bits[:]; assert w[o:o+8] == [0,1,1,0,1,0,1,1]; w[o:o+8] = [1,1,0,1,0,1,0,1]
        c = 0
        for j, b in enumerate(w): c = 3**b * c + b * 2**j
        Cs.append(c)
    return sum(bits), Cs[0], Cs[1], offers[:2], bits

def records(N):
    best = 2.0; out = []
    for q in range(1, N + 1):
        d = float(abs(q * SIG - round(q * SIG)))
        if d < best: best = d; out.append((q, d))
    return out

if __name__ == "__main__":
    what = sys.argv[1]
    if what == "records":
        print("sigma = 520 log_3 2 =", str(SIG)[:20])
        print("record Q (||Q sigma|| smaller than all earlier) up to 20000:", [(q, "%.3g" % d) for q, d in records(20000)])
        print("q*sigma distances for q=599:", float(abs(599 * SIG - round(599 * SIG))))
