"""Exact lift, last-visit and product checks. Conditional characters use complex floats."""
from bisect import bisect_left
from cmath import exp
from collections import Counter, defaultdict
from itertools import accumulate, combinations, product
from math import cos, pi
from pathlib import Path
from random import Random
from runpy import run_path

PC = run_path(str(Path(__file__).with_name("check_phase_code.py")))
centred, forward = PC["centred"], PC["forward"]


def lift(f, q, n, i, p):
    P, H = q * 3**p, 1 << (n-i)
    z = centred(f*pow(P, -1, H), H)
    A = z*P
    assert (A-f) % H == 0 and A % P == 0 and -H*P <= 2*A < H*P
    return A


def rows(f, q, n, counts, ks, stats):
    paths = {}
    for k in ks:
        traj = []
        for m, s in enumerate(counts):
            i = 2*m
            A = lift(f, q, n, i, k+s+1)
            P, H = q*3**(k+s+1), 1 << (n-i)
            if m and A != traj[-1]:
                assert max(16*abs(A)*lastP*lastH, 16*abs(traj[-1])*P*H) >= P*H*lastP*lastH
                stats["changes"] += 1
            if k != ks[0] and paths[ks[0]][m] % P == 0:
                assert paths[ks[0]][m] == A
                stats["extensions"] += 1
            traj.append(A)
            lastP, lastH = P, H
        paths[k] = traj
    return paths


def products(f, q, n, counts, k, row, stats):
    # Use all maximal constant runs with at least one edge.
    pieces = []
    left = 0
    for i in range(1, len(row)+1):
        if i == len(row) or row[i] != row[left]:
            if left < i-1:
                pieces.append((left, i-1, row[left]))
            left = i
    for j, (l, r, A) in enumerate(pieces):
        P = q*3**(k+counts[r]+1)
        assert A % P == 0 and (f-A) % (1 << (n-2*l)) == 0
        if j+1 == len(pieces):
            assert abs(A) <= (1 << (n-2*r))*P
            continue
        t, _, B = pieces[j+1]
        diff = A-B
        assert diff % ((1 << (n-2*t))*P) == 0
        assert abs(diff) <= (1 << (n-2*t))*P*3**(2*(t-r))
        stats["differences"] += 1


def pair_check(n, counts, q, k, t, kk, tt, A, B, w):
    R = abs(A-B)
    assert R > 0
    p = k+counts[t]+1
    pp = kk+counts[tt]+1
    h, hh = n-2*t, n-2*tt
    for z, e in ((p, h), (pp, hh)):
        assert R % (q*3**z) == 0 and R <= q*3**(z+w)*(1 << e)
        for H in h, hh:
            assert (R << w) % (q*3**z*(1 << H)) == 0
    assert abs(p-pp) <= 2*w and abs(h-hh) <= 3*w and abs(k-kk) <= 5*w


def exhaustive(stats):
    n = 10
    for gaps in product(range(3), repeat=n//2):
        s = list(accumulate(gaps, initial=0))
        for f, q in ((2, 1), (-6, 1), (14, 3), (54, 5), (130, 9), (486, 1)):
            paths = rows(f, q, n, s, range(7), stats)
            moves = defaultdict(list)
            for k, row in paths.items():
                products(f, q, n, s, k, row, stats)
                for t, j in combinations(range(len(row)), 2):
                    A, B = row[t], row[j]
                    if A != B:
                        moves[A, B].append((k, t, 2*(j-t)))
                        if A in row[t+2:j] and row[t+1] != A:
                            stats["temporary returns"] += 1
            for (A, B), options in moves.items():
                for (k, t, w), (kk, tt, ww) in combinations(options, 2):
                    pair_check(n, s, q, k, t, kk, tt, A, B, max(w, ww))
                    stats["common moves"] += 1
                    if k != kk:
                        stats["different counts"] += 1


def multiscale(stats):
    rng = Random(5499)
    n, r = 832, 512
    for run in range(6):
        bits = [rng.randrange(2) for _ in range(r)]
        s = list(accumulate((bits[i]+bits[i+1] for i in range(0, r, 2)), initial=0))
        q = (1, 3, 5)[run % 3]
        c = q*3**(s[-1]+121) if run % 2 else 0
        f = c + (-1)**(run//2) * q * 3**157 * (1 << (n-r))
        paths = rows(f, q, n, s, range(121), stats)
        dates = {}
        changes = {}
        masks = {}
        for k, row in paths.items():
            assert row[0] == f and row[-1] == c
            last = max(i for i, A in enumerate(row) if A == f)
            dates[k] = 2*last
            changes[k] = [2*(i-last) for i in range(last+1, len(row)) if row[i] != row[i-1]]
            assert 2 in changes[k]
            products(f, q, n, s, k, row, stats)
            # B=80 in (7) with d=1/4. The test has only 512 interior dates.
            masks[k] = {j for j in range(10) if any(2**j <= 32*x <= 32*160*2**j
                                                      for x in changes[k])}
        for k, kk in combinations(paths, 2):
            d = max(kk-k, abs(dates[k]-dates[kk]))
            if d < 64:
                continue
            w = 2*(d//32)
            assert 5*w < d
            def later(index):
                j = bisect_left(changes[index], w)
                return j < len(changes[index]) and changes[index][j] <= 80*d
            assert later(k) or later(kk)
            assert d.bit_length()-1 in masks[k] | masks[kk]
            stats["separated scales"] += 1
            if c:
                stats["nonzero common end"] += 1


def signs(stats):
    n = 8
    groups = defaultdict(list)
    for x in range(1 << n):
        bits = forward(n, x)[0]
        g = tuple(bits[i]+bits[i+1] for i in range(0, n, 2))
        groups[g].append((x, bits))
    for v, q in ((1, 1), (7, 3), (-9, 5), (31, 9), (60, 13), (81, 1)):
        for g, entries in groups.items():
            s = tuple(accumulate(g, initial=0))
            j = 0
            for i, total in enumerate(g):
                M = 1 << (n-2*i)
                A = lift(2*v, q, n, 2*i, s[i]+1)
                if total == 1 and 16*abs(A) >= M*q*3**(s[i]+1):
                    j += 1
            data = [(exp(2j*pi*((v*x*pow(q, -1, 1 << n)) % (1 << n))/(1 << n)), bits)
                    for x, bits in entries]
            for mask in range(1 << (n//2)):
                for edges in range(1 << (n//2-1)):
                    degree = 0 if not edges else (2 if edges & (edges >> 1) else 1)
                    def sign(bits):
                        single = sum(bits[2*i] for i in range(n//2) if mask >> i & 1)
                        cross = sum(bits[2*i]*bits[2*i+2] for i in range(n//2-1)
                                    if edges >> i & 1)
                        return (-1)**(single+cross)
                    mean = sum(y*sign(bits) for y, bits in data)/len(data)
                    assert abs(mean) <= cos(pi/32)**(j/(degree+1)) + 1e-11
                    stats["signs"] += 1


if __name__ == "__main__":
    totals = Counter()
    exhaustive(totals)
    multiscale(totals)
    signs(totals)
    assert all(totals[x] for x in ("different counts", "temporary returns", "differences",
                                   "separated scales", "nonzero common end", "signs"))
    print("Phase changes", dict(totals))
