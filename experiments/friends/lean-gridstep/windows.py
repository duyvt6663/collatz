"""Exact forward check of the backward recurrence in Collatz.WindowCount.

W19 phase cells, W23 fixed reference, W27 pair correction. Inspired by
pair_flow.py's packed polynomials. No floating point or third party packages.
"""
from fractions import Fraction
from functools import lru_cache
import sys

P, Q, M = 114208327604, 72057431991, 10**21
N = 41


@lru_cache(None)
def lo(r):
    b = 100000 * Q * 2**26
    a = M * (b - 69315 * r) // b
    for _ in range(26):
        a = a*a // M
    return max(M//2, a)


def cell(B, S, tip, top, cut, z, w):
    f = [(z + j*P)//Q for j in range(N+1)]
    ends = [(z + j*P) % Q + w-z for j in range(N+1)]
    assert z < w <= Q and max(ends) <= Q
    width = B*M*(w-z+3)*69315 // (lo(w)*100000*Q)
    phi = [0]
    for h in range(1, cut+N+1):
        phi.append(min(top, phi[-1] + S*(2**h-1)//(2*2**h)))
    assert phi[cut] == top <= N*(S//4)
    # There are < 2^(cut + f[j]) possible prefixes per starting
    # height, by recording the subset of shortcut times of odd steps.
    # The products with capacities below are summed outside the packing.
    bits = 96
    assert cut * 2**(cut+f[-1]) < 2**bits
    mask = (1 << (top*bits)) - 1
    rows = [1]*cut
    for j in range(N):
        inc = f[j+1] - f[j]
        assert inc in (1, 2)
        # Undo the destination potential after summing allowable sources.
        # Prefixes already costing top cannot contribute to a shortfall.
        sums = [0]*(len(rows)+1)
        for h in reversed(range(len(rows))):
            sums[h] = sums[h+1] + (rows[h] << (phi[h]*bits))
        out = []
        for H in range(len(rows)+inc-1):
            fee = S*lo(ends[j+1])*(2**H-1)//(M*2**H)
            a = sums[max(0, H+1-inc)]
            if j == 0 and H == 0:
                a = rows[0] + (sums[1] << (tip*bits))
            if j == 40:
                if H == 0:
                    a = (rows[0] << (tip*bits)) + sums[1]
                else:
                    fee += tip
            out.append(((a << (bits*fee)) >> (bits*phi[H])) & mask)
        rows = out
    hist = [0]*top
    for H, row in enumerate(rows):
        m = (width+1)*2**H // 2**(f[-1]+1) + 1
        data = row.to_bytes(12*top, 'little')
        for i in range(top):
            hist[i] += (m-m//3)*int.from_bytes(data[12*i:12*i+12], 'little')
    left = w-z
    target = top
    for i, a in enumerate(hist):
        left -= a
        if left <= 0:
            target = max(i, tip)
            break
    cost = sum((target-i)*hist[i] for i in range(target))
    return target-tip, cost


def run(level=2323, S=1024, tip=246, top=5248, cut=12):
    B = level*2**60
    cuts = sorted({-j*P % Q for j in range(N+1)})+[Q]
    credit = debit = 0
    for z, w in zip(cuts, cuts[1:]):
        t, cost = cell(B, S, tip, top, cut, z, w)
        print(z, w, t, cost, flush=True)
        credit += t*(w-z)
        debit += cost
    lower = credit - debit - 2*N*top - N*tip
    print('credit', credit, 'debit', debit, 'lower', lower)
    upper = (Fraction(50000000, 69314718) / Fraction(999999999, 1000000000)
             - Fraction(lower, Q*N*S))
    # W17 rational log bounds used in Collatz.Cycles.
    delta = Fraction(P*69314718055994530941723212145817
                     - Q*109861228866810969139524523692253, 10**32)
    required = 3*B*delta/Q
    print('mean ceiling times 10^9', -(-10**9*upper // 1))
    print('required mean floor times 10^9', 10**9*required // 1)
    if (level, S, tip, top, cut) == (2323, 1024, 246, 5248, 12):
        assert lower == 323288420338136
        assert upper < Fraction(614487, 1000000) < required


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run(*map(int, sys.argv[1:]))
