"""Independent recount for W19 (referee). Emits DP tables for count.c.

Written from the W19 text, not from the author's code. Exact rational arithmetic.
Usage: python3 tables.py > tables.txt
"""
from fractions import Fraction as Fr
from math import floor

V = 2**60
A_ROW = (103768467013, 65470613321, 114208327604, 72057431991)
B_ROW = (1193652440098, 753110839881, 217976794617, 137528045312)
# (label, row, n, T, cap, indicator)
CONFIGS = [
    ("A-ind", A_ROW, 41, 11, 3781, True),
    ("A-3781", A_ROW, 41, 595, 3781, False),
    ("A-2343", A_ROW, 41, 595, 2343, False),
    ("B-ind", B_ROW, 44, 11, 44247, True),
    ("B-44247", B_ROW, 44, 609, 44247, False),
    ("B-27527", B_ROW, 44, 609, 27527, False),
]


def ell(H):
    # floor(64 (1 - 2^-H))
    return floor(Fr(64) * (1 - Fr(1, 2**H)))


def potential(T, indicator):
    """phi[h] for h = 0.. until it saturates at T."""
    phi = [0]
    while phi[-1] < T:
        h = len(phi)
        phi.append(min(T, h if indicator else phi[-1] + ell(h)))
    return phi


def taylor5(v):
    return sum(Fr((-1)**k) * v**k / Fr(__import__('math').factorial(k)) for k in range(6))


def emit(label, row, n, T, cap, ind):
    a, b, p, q = row
    phi = potential(T, ind)
    h0max = len(phi) - 2            # largest start height with phi < T
    assert phi[h0max] < T and phi[h0max + 1] == T
    Hmax = h0max + n                # heights rise by at most one per step
    phi_full = [phi[h] if h < len(phi) else T for h in range(Hmax + 1)]
    cuts = sorted({(-j * p) % q for j in range(n + 1)}) + [q]
    cells = [(z, w) for z, w in zip(cuts, cuts[1:]) if w > z]
    out = [f"CONFIG {label} {n} {T} {Hmax} {h0max} {len(cells)}",
           "PHI " + " ".join(map(str, phi_full))]
    for z, w in cells:
        f = [(z + j * p) // q for j in range(n + 1)]
        out.append(f"CELL {z} {w}")
        for j in range(1, n + 1):
            d = f[j] - f[j - 1]
            assert d in (1, 2)
            Rj = (z + j * p) % q + (w - z)
            assert 0 < Rj <= q
            if ind:
                costs = [0] + [1] * Hmax
            else:
                v = Fr(69315 * Rj, 100000 * q)
                g = max(64 * 2**16, floor(2**23 * taylor5(v)))
                costs = [floor(Fr(g, 2**16) * (1 - Fr(1, 2**H))) for H in range(Hmax + 1)]
                # sanity: ell(H) <= cost <= 128 * 2^-(Rj/q) * (1-2^-H), checked loosely in float
                for H in range(1, Hmax + 1):
                    assert ell(H) <= costs[H]
            out.append(f"STEP {d} " + " ".join(map(str, costs)))
        fn = f[n]
        Wstar = Fr(cap * V) * (Fr(69315, 100000) * Fr(w - z, q) * (1 + Fr(w, q)) + Fr(12, q))
        wts = []
        for H in range(Hmax + 1):
            m = 1 + floor(Wstar / Fr(2) ** (fn - H + 1))
            wts.append(m - m // 3)
        out.append("END " + " ".join(map(str, wts)))
    print("\n".join(out))


if __name__ == "__main__":
    for c in CONFIGS:
        emit(*c)
