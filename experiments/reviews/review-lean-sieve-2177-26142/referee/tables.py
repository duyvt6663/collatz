"""Referee table builder for the 41-transition sieve count (written from the prose
of NOTES-round2/3 and the Lean definitions in WindowPrice/WindowCapacity/WindowCount).
Usage: python3 -B tables.py ROW LEVEL OUTDIR   -> one table file per cell.
Exact integer arithmetic only.
"""
import sys, os

ROWS = {"A": (114208327604, 72057431991), "B": (217976794617, 137528045312)}
M = 10**21
S, TIP, TOP, CUT, N = 256, 64, 1792, 16, 41
if len(sys.argv) > 4:            # optional S TIP TOP CUT (round-two scheme: 1024 246 5248 12)
    S, TIP, TOP, CUT = map(int, sys.argv[4:8])
HMAX = CUT - 1 + N + 2          # heights rise by at most one per step


def lo(q, r):
    # Lean Window.lo: max(M/2, 26 squarings of floor(M(b-69315 r)/b)), b = 10^5 q 2^26
    b = 100000 * q * 2**26
    a = M * (b - 69315 * r) // b
    for _ in range(26):
        a = a * a // M
    return max(M // 2, a)


def base(H):
    return S * (2**H - 1) // (2 * 2**H)


def phi_table():
    out, acc = [], 0
    for h in range(HMAX + 1):
        if h > 0:
            acc += base(h)
        out.append(min(TOP, acc))
    return out


def cells(p, q):
    cuts = sorted({(-j * p) % q for j in range(N + 1)}) + [q]
    return list(zip(cuts, cuts[1:]))


def build(row, level, outdir):
    p, q = ROWS[row]
    B = level * 2**60
    phi = phi_table()
    assert phi[CUT] == TOP and TOP <= N * (S // 4), "valid"
    os.makedirs(outdir, exist_ok=True)
    for k, (z, w) in enumerate(cells(p, q)):
        pos = [(z + j * p) % q for j in range(N + 1)]
        turns = [(z + j * p) // q for j in range(N + 1)]
        assert all(pos[j] + (w - z) <= q for j in range(N + 1)), "good"
        f = turns[N]
        width = B * M * (w - z + 3) * 69315 // (lo(q, w) * 100000 * q)
        assert width + 1 <= 128 * 2**(f + 1), "small"
        caps = []
        for H in range(HMAX + 1):
            m = (width + 1) * 2**H // 2**(f + 1) + 1
            caps.append(m - m // 3)
        lines = [f"{row} {k} {z} {w} {TIP} {TOP} {CUT} {N} {HMAX}"]
        lines.append(" ".join(map(str, phi)))
        lines.append(" ".join(map(str, caps)))
        for j in range(N):
            inc = turns[j + 1] - turns[j]
            assert inc in (1, 2)
            r = pos[j + 1] + (w - z)          # upper end of the destination's phase range
            L = lo(q, r)
            prices = [S * L * (2**H - 1) // (M * 2**H) for H in range(HMAX + 1)]
            lines.append(f"{inc} " + " ".join(map(str, prices)))
        with open(os.path.join(outdir, f"{row}{k:02d}.tab"), "w") as fh:
            fh.write("\n".join(lines) + "\n")
    print(row, level, "cells", len(cells(p, q)))


if __name__ == "__main__":
    build(sys.argv[1], int(sys.argv[2]), sys.argv[3])
