#!/usr/bin/env python3
"""I11 bridge, done right: the 2-adic conjugacy (Monks, arXiv:2508.10153) instead of bit identity.

Both the F2 map and Collatz are conjugate to the shift on parity sequences (each first-k parity
vector <-> residue mod 2^k / mod q^k is a bijection; checked in bridge.py). So "the same point" on
both sides means "the same parity sequence", not "the same bits".

Checks (all exact, with fractions / int bitmasks):
 1. Toy map T_q (A=1+q, B=1, the proved one): every polynomial reaches 1, whose parity sequence is
    all 1s, which on the Collatz side is the 2-adic fixed point -1 ((3*(-1)+1)/2 = -1). So the image
    of a polynomial is a rational x in the backward tree of -1. We compute it for all polys of
    degree <= D and test sign, denominator, integrality, and that Collatz really sends it to -1 with
    the same parity vector.
 2. The Collatz cycle {1,2} (parity 1,0,1,0,...) corresponds on the T_q side to g = 1/(1+q+q^2),
    a non-polynomial power series: (1+q)g+1 = q^2 g. Checked to precision q^K.
 3. Monks' map T_{1,1+q^2}: x -> x/q if q|x, else (x+1+q^2)/q. Polynomials' orbits end in the
    2-cycle {1,q} (<-> {1,2}) or fixed points 0, 1+q (<-> 0, -1). For every n < 2^B we build the
    power series Phi(n) with n's Collatz parity sequence, ending on the cycle {1,q}, and record
    deg Phi(n) vs the number of Collatz steps of n to reach 1.

Run: python3 conjugacy.py [D] [B]  (defaults 16, 16). Writes conjugacy_results.json.
"""
import json, os, sys, time
from fractions import Fraction
from collections import Counter

def Tq(f): return ((f ^ (f << 1)) ^ 1) >> 1 if f & 1 else f >> 1
Q2 = 0b101  # 1 + q^2
def Tm(f): return (f ^ Q2) >> 1 if f & 1 else f >> 1   # Monks T_{1,1+q^2}
def collatz_q(x):  # Collatz on 2-adic rationals (odd denominators)
    return (3 * x + 1) / 2 if x.numerator % 2 else x / 2

def main(D=16, B=16):
    t0 = time.time(); out = {"D": D, "B": B}
    # 1. images of polynomials under the toy conjugacy
    signs = Counter(); dens_pow3 = 0; integral = 0; ok_forward = 0; total = 0; ex = []
    for f in range(1, 1 << (D + 1)):
        par = []; g = f
        while g != 1:
            par.append(g & 1); g = Tq(g)
        x = Fraction(-1)
        for p in reversed(par):
            x = (2 * x - 1) / 3 if p else 2 * x
        total += 1
        signs["neg" if x < 0 else ("zero" if x == 0 else "pos")] += 1
        d = x.denominator
        while d % 3 == 0: d //= 3
        dens_pow3 += d == 1
        integral += x.denominator == 1
        y = x; good = True
        for p in par:
            if (y.numerator % 2) != p: good = False; break
            y = collatz_q(y)
        ok_forward += good and y == -1
        if f < 16: ex.append(dict(poly_bits=bin(f)[2:], image=str(x)))
    out["toy_images"] = dict(polys=total, signs=dict(signs), denominator_power_of_3=dens_pow3,
                             integer_images=integral, forward_check_reaches_minus1=ok_forward,
                             examples=ex)
    # 2. g = 1/(1+q+q^2) as truncated power series, T_q^2 g == g ?
    K = 64
    g = 0; r = 1  # long division of 1 by (1+q+q^2) in F2[[q]]
    for i in range(K):
        if r >> i & 1:
            g |= 1 << i; r ^= 0b111 << i
    h = Tq(Tq(g))
    mask = (1 << (K - 3)) - 1
    out["two_cycle_series"] = dict(g_low_bits=bin(g & 0xFFFF)[2:], parity_first=[g & 1, Tq(g) & 1],
                                   T2g_equals_g_low_bits=(h & mask) == (g & mask))
    # 3. Monks map: degree of Phi(n) vs Collatz step count
    rel = Counter(); attract = Counter(); pos_int = 0; checked = 0
    for n in range(2, 1 << B):
        par = []; m = n
        while m != 1:
            par.append(m & 1); m = (3 * m + 1) >> 1 if m & 1 else m >> 1
        x = 1  # the point 1 of the {1,q} cycle <-> Collatz 1
        for p in reversed(par):
            x = (x << 1) ^ Q2 if p else x << 1
        # forward check
        y = x; good = True
        for p in par:
            if (y & 1) != p: good = False; break
            y = Tm(y)
        checked += good and y == 1
        rel[(x.bit_length() - 1) - len(par)] += 1
    out["monks_phi"] = dict(n_range=[2, (1 << B) - 1], forward_check_ok=checked,
                            deg_phi_minus_steps_hist={str(k): v for k, v in sorted(rel.items())})
    # 3b. all polys deg <= D under Monks map: attractor, and image on the Collatz side
    pos_int = 0; by_att = Counter(); bad = 0
    for f in range(1, 1 << (D + 1)):
        par = []; g = f; seen = set()
        while g not in (0, 1, 2, 3):   # 0, 1+q (=3) fixed; {1, q(=2)} 2-cycle
            par.append(g & 1); g = Tm(g)
            if len(par) > 4 * (D + 4): bad += 1; break
        att = {0: "0", 3: "1+q", 1: "{1,q}", 2: "{1,q}"}[g]
        by_att[att] += 1
        if att == "{1,q}":
            x = Fraction(1 if g == 1 else 2)
            for p in reversed(par):
                x = (2 * x - 1) / 3 if p else 2 * x
            pos_int += x.denominator == 1 and x > 0
    out["monks_polys"] = dict(polys=(1 << (D + 1)) - 1, attractors=dict(by_att), no_attractor=bad,
                              cycle_polys_mapping_to_positive_integers=pos_int)
    out["seconds"] = round(time.time() - t0, 1)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "conjugacy_results.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    print(json.dumps(out, indent=1))

if __name__ == "__main__":
    a = sys.argv[1:]
    main(int(a[0]) if a else 16, int(a[1]) if len(a) > 1 else 16)
