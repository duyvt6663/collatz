"""Exact forward check for the 41-transition verified-predecessor sieve.

The Lean certificates run backwards and share suffixes. Here a polynomial
at each (height, mark) counts prefixes by cost. Compare with the Lean source after counting.
"""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import re

N, CUT, M = 41, 16, 10**21
BITS = 96
ROWS = {"A": (114208327604, 72057431991), "B": (217976794617, 137528045312)}


@lru_cache(None)
def lo(q, r):
    b = 100000 * q * 2**26
    x = M * (b - 69315 * r) // b
    for _ in range(26):
        x = x*x // M
    return max(M//2, x)


def cell(B, p, q, S, top, tip, z, w):
    f = [(z+j*p)//q for j in range(N+1)]
    ends = [(z+j*p) % q + w-z for j in range(N+1)]
    assert z < w <= q and max(ends) <= q
    width = B*M*(w-z+3)*69315 // (lo(q, w)*100000*q)
    assert width+1 <= 128*2**(f[-1]+1)
    phi = [0]
    for h in range(1, CUT+N+1):
        phi.append(min(top, phi[-1] + S*(2**h-1)//(2*2**h)))
    assert phi[CUT] == top <= N*(S//4)
    # A prefix is determined by its starting height and the subset of
    # times 1..cut-1+f[-1] that are the next odd positions.
    assert CUT*2**(CUT+f[-1]) < 2**BITS
    mask = (1 << (BITS*top)) - 1
    rows = [(1, 0)]*CUT
    for j in range(N):
        inc = f[j+1] - f[j]
        assert inc in (1, 2)
        # Sum unmarked sources of height >= h. Marked sources can
        # contribute only via exponents 1 and 2, counted separately.
        sums = [0]*(len(rows)+1)
        for h in reversed(range(len(rows))):
            sums[h] = sums[h+1] + (rows[h][0] << (BITS*phi[h]))
        out = []
        for H in range(len(rows)+inc-1):
            # h1 and h2 are the predecessors with exponent 1 and 2.
            h1 = H+1-inc
            h2 = h1+1
            ordinary = sums[max(0, h1)]
            if H == 0 and inc == 2:
                ordinary -= rows[1][0] << (BITS*phi[1])
            if h2 < len(rows):
                ordinary += rows[h2][1] << (BITS*phi[h2])
            marked = 0
            if h1 >= 0:
                marked = rows[h1][1] << (BITS*phi[h1])
                if h1 == 0:
                    marked += rows[0][0]
                    ordinary -= rows[0][0]
            fee = S*lo(q, ends[j+1])*(2**H-1)//(M*2**H)
            if j in (0, N-1) and H == 0:
                zero = sum(rows[0])
                nonzero = ordinary + marked - zero
                assert nonzero >= 0
                if j == 0:
                    ordinary += (nonzero << (BITS*tip)) - nonzero
                elif inc == 1:
                    marked <<= BITS*tip
                else:
                    ordinary += (zero << (BITS*tip)) - zero
            elif j == N-1:
                fee += tip
            out.append(tuple(((a << (BITS*fee)) >> (BITS*phi[H])) & mask
                             for a in (ordinary, marked)))
        rows = out
    hist = [0]*top
    for H, pair in enumerate(rows):
        m = (width+1)*2**H // 2**(f[-1]+1) + 1
        size = BITS//8
        data = sum(pair).to_bytes(size*top, 'little')
        for i in range(top):
            hist[i] += (m-m//3)*int.from_bytes(data[size*i:size*(i+1)], 'little')
    left = w-z
    target = top
    for i, a in enumerate(hist):
        left -= a
        if left <= 0:
            target = max(i, tip)
            break
    cost = sum((target-i)*hist[i] for i in range(target))
    return target-tip, cost


def run(row, level, S, tip, verbose=True):
    p, q = ROWS[row]
    B = level*2**60
    top = S*7
    cuts = sorted({-j*p % q for j in range(N+1)})+[q]
    credit = debit = 0
    pairs = []
    for z, w in zip(cuts, cuts[1:]):
        t, cost = cell(B, p, q, S, top, tip, z, w)
        if verbose:
            print(z, w, t, cost)
        pairs.append((z, w, t, cost))
        credit += t*(w-z)
        debit += cost
    need = credit-debit-2*N*top-N*tip
    upper = (Fraction(50000000, 69314718) / Fraction(999999999, 1000000000)
             - Fraction(need, q*N*S))
    delta = Fraction(p*69314718055994530941723212145817
                     - q*109861228866810969139524523692253, 10**32)
    required = 3*B*delta/q
    print(row, level, S, tip, 'credit', credit, 'debit', debit, 'need', need)
    print('mean ceiling times 10^9', -(-10**9*upper // 1),
          'required floor', 10**9*required // 1,
          'coefficient ceiling times 10^6', -(-level*10**6*upper/required // 1), flush=True)
    return pairs, need, upper < required


def check(row, level):
    pairs, _, passed = run(row, level, 256, 64)
    assert passed
    path = Path(__file__).resolve().parents[3] / 'Collatz' / 'WindowSieveCells.lean'
    pattern = (rf'theorem cell{row}([0-9]+) : short \(filtered \.{row.lower()}\) level{row} '
               r'([0-9]+) ([0-9]+) ([0-9]+) = ([0-9]+) := by')
    actual = sorted(tuple(map(int, m)) for m in re.findall(pattern, path.read_text()))
    assert actual == [(i, *pair) for i, pair in enumerate(pairs)]
    print(row, 'matched all', len(actual), 'cells')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check('B', 26142)
    check('A', 2177)
