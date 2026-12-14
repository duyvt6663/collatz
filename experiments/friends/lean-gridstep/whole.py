"""Independent forward check of whole-window certificates (round 4).

Polynomials count prefixes by price. The Lean checker works backwards.
Run with python3 -B from the repository root.
"""
from fractions import Fraction
from pathlib import Path
import re

from sieve import M, ROWS, lo

CUT, BITS = 18, 104


def cell(N, B, p, q, S, top, tip, z, w, probe):
    limit = {'old': 2, 'sixteenth': 2, 'four': 4, 'all': CUT+N}.get(probe, 6)
    f = [(z+j*p)//q for j in range(N+1)]
    ends = [(z+j*p) % q + w-z for j in range(N+1)]
    assert z < w <= q and max(ends) <= q
    width = B*M*(w-z+3)*69315 // (lo(q, w)*100000*q)
    assert width+1 <= 128*2**(f[-1]+1)
    phi = [0]
    for h in range(1, CUT+N+1):
        step = S*(2**h-1)//(2*2**h)
        if h <= 2 and probe != 'potential':
            step = S*(14 if h == 1 else 20)//100
        phi.append(min(top, phi[-1] + step))
    assert phi[CUT] == top <= N*(S//4)
    # A prefix is determined by its starting height and the subset of
    # times 1..cut-1+f[-1] that are the next odd positions.
    assert CUT*2**(CUT+f[-1]) < 2**BITS
    mask = (1 << (BITS*top)) - 1
    rows = [(1 << (BITS * (S*lo(q, w)*(2**h-1)//(M*2**h))), 0)
            for h in range(CUT)]
    if probe == 'destinations':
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
            removed = 0
            if probe == 'binary':
                # Counterfactual. All long jumps forbidden.
                removed = sums[min(len(rows), max(2, h2+1))]
            if inc == 2 and H == 0 and probe != 'binary':
                # A smaller predecessor below B would merge here.
                stop = 4 if probe == 'sixteenth' else limit
                removed = sum(rows[h][0] << (BITS*phi[h]) for h in range(3, stop, 2)
                              if h < len(rows))
            ordinary -= removed
            if j in (0, N-1):
                # Exponents >= 3 come only from unmarked sources of
                # height >= 2, and are charged before transferring the new marks.
                jumps = sums[min(len(rows), max(2, h2+1))] - removed
                assert ordinary >= jumps
                if j == 0:
                    ordinary += (jumps << (BITS*tip)) - jumps
                else:
                    ordinary = jumps + ((ordinary-jumps) << (BITS*tip))
                    marked <<= BITS*tip
            if inc == 2 and H == 1 and probe != 'binary':
                # At a=3,5 the smaller predecessor has a verified half.
                transfer = sum(rows[h][0] << (BITS*phi[h]) for h in range(2, limit, 2)
                               if h < len(rows))
                if j == 0:
                    transfer <<= BITS*tip
                assert transfer <= ordinary
                marked += transfer
                ordinary -= transfer
            out.append(tuple(((a << (BITS*fee)) >> (BITS*phi[H])) & mask
                             for a in (ordinary, marked)))
        rows = out
    hist = [0]*top
    # The fractional model is a diagnostic only. Multiply through
    # by a common denominator so no floating point enters.
    scale = 3*2**(f[-1]+1) if probe == 'density' else 1
    for H, pair in enumerate(rows):
        m = (width+1)*2**H // 2**(f[-1]+1) + 1
        capacity = m-m//3 if scale == 1 else 2*(width+1)*2**H
        size = BITS//8
        data = sum(pair).to_bytes(size*top, 'little')
        for i in range(top):
            hist[i] += capacity*int.from_bytes(data[size*i:size*(i+1)], 'little')
    left = scale*(w-z)
    target = top
    for i, a in enumerate(hist):
        left -= a
        if left <= 0:
            target = max(i, tip)
            break
    cost = sum((target-i)*hist[i] for i in range(target))
    return target-tip, Fraction(cost, scale) if scale > 1 else cost


def run(row, level, N, S, tip, probe=None, split=None):
    p, q = ROWS[row]
    B = level*2**60
    top = S*8
    cuts = sorted({-j*p % q for j in range(N+1)})+[q]
    if split is not None:
        extra = []
        for z, w in zip(cuts, cuts[1:]):
            k = (z+N*p)//q

            def ratio(x, y):
                width = B*M*(y-x+3)*69315 // (lo(q, y)*100000*q)
                return (width+1)*2**split // 2**(k+1)

            m, mid = ratio(z, w), (z+w)//2
            if m % 2 and ratio(z, mid) == m//2 == ratio(mid, w):
                extra.append(mid)
        cuts = sorted(cuts+extra)
        print('cells', len(cuts)-1)
    credit = debit = 0
    pairs = []
    for z, w in zip(cuts, cuts[1:]):
        t, cost = cell(N, B, p, q, S, top, tip, z, w, probe)
        pairs.append((z, w, t, cost))
        credit += t*(w-z)
        debit += cost
    need = credit-debit-2*N*top-N*tip
    slots = N if probe == 'destinations' else N+1
    upper = (Fraction(50000000, 69314718) / Fraction(999999999, 1000000000)
             - Fraction(need, q*slots*S))
    delta = Fraction(p*69314718055994530941723212145817
                     - q*109861228866810969139524523692253, 10**32)
    required = 3*B*delta/q
    print(row, level, S, tip, 'credit', credit, 'debit', debit, 'need', need)
    print('mean ceiling times 10^9', -(-10**9*upper // 1),
          'required floor', 10**9*required // 1,
          'coefficient ceiling times 10^6', -(-level*10**6*upper/required // 1), flush=True)
    return pairs, need, upper < required


def check(row, level, n):
    pairs, _, ok = run(row, level, n, 576, 360)
    assert ok
    path = Path(__file__).resolve().parents[3] / 'Collatz' / 'WindowWholeCells.lean'
    source = path.read_text()
    assert f'abbrev level{row} : ℕ := {level} * 2^60' in source
    assert '⟨576,360,4608,18,G,true,true⟩' in source
    pattern = (rf'theorem cell{row}([0-9]+) : short \(scheme \.{row.lower()}\) level{row} '
               r'([0-9]+) ([0-9]+) ([0-9]+) = ([0-9]+) := by')
    actual = sorted(tuple(map(int, m)) for m in re.findall(pattern, source))
    assert actual == [(i, *pair) for i, pair in enumerate(pairs)]
    print(row, 'matched all', len(actual), 'cells')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check('A', 2159, 41)
    check('B', 25529, 44)
