"""Exact two-arm prefix grouping. Compare with a direct scan on small shells."""
from collections import Counter, defaultdict
from math import isqrt
from runpy import run_path
from pathlib import Path

base = run_path(str(Path(__file__).with_name("check_landing_table.py")))
step, landing = base["step"], base["landing"]


def include(t, n, x, y, k, l, test):
    # x,y are the current affine intercepts. A common slope and equal
    # intercepts force a merger for every lift of this prefix.
    if k == l and x == y:
        return False
    if test == "small":
        # A nonvacuous finite test in place of the asymptotic cutoffs.
        if abs(2*k-t) > 7 or abs(2*l-t) > 7:
            return False
        if t >= n//2 and k == l:
            return False
    elif test == "trim":
        if max(abs(2*k-t), abs(2*l-t)) > 8*isqrt(n*n.bit_length()):
            return False
        for z, count in ((x, k), (y, l)):
            if 3**count > (1 << t)*n**10 or z > 3**count + 3*n**10:
                return False
        gap = abs(l-k)
        if abs(3**max(k-l, 0)*y - 3**max(l-k, 0)*x) > 4*3**gap*n**10:
            return False
        if (3**min(k, l) << (n-t)) <= 32:
            return False
    else:
        assert test == "full"
    return True


WITNESSES = 5


def grouped(n, mod, test):
    # Key is (left intercept, right intercept, odd counts, low word mod mod).
    # Track weight and the first few examples. Examples lift by appending the same bit.
    states = {(0, 2, 0, 0, 0): (1, [0])}
    for t in range(n):
        new = {}
        for (x, y, k, l, u), (weight, first) in states.items():
            for bit in (0, 1):
                a, b = x+bit*3**k, y+bit*3**l
                h, j = k+a%2, l+b%2
                r, s = step(a), step(b)
                if not include(t+1, n, r, s, h, j, test):
                    continue
                residue = (u+(bit << t)) % mod
                key = (r, s, h, j, residue)
                seeds = [z+(bit << t) for z in first]
                old, previous = new.get(key, (0, []))
                new[key] = (old+weight, sorted(seeds+previous)[:WITNESSES])
        states = new

    res = 2 if mod == 3 else 128
    out = {}
    for (x, y, k, l, u), value in states.items():
        if ((1 << n)+u) % mod == res:
            out[x+3**k, y+3**l, k, l] = value
    return out


def direct(n, mod, test):
    out = {}
    res = 2 if mod == 3 else 128
    for z in range(1 << n, 2 << n):
        if z % mod != res:
            continue
        a, b, k, l = z, z+2, 0, 0
        for i in range(1, n+1):
            k, l = k+a%2, l+b%2
            a, b = step(a), step(b)
            q = z >> i
            if not include(i, n, a-q*3**k, b-q*3**l, k, l, test):
                break
        else:
            key = (a, b, k, l)
            old, first = out.get(key, (0, []))
            out[key] = old+1, (first+[z-(1 << n)])[:WITNESSES]
    return out


def compare_landings(n, mod, states, floor, deadline):
    # The trim guard keeps every value above the floor through date n.
    assert floor == 32
    tab = Counter()
    for (x, y, _, _), (weight, _) in states.items():
        a, b = (landing(z, floor, deadline-n) for z in (x, y))
        if a and b and a[0] != b[0]:
            tab[a[0], b[0]] += weight
    # Compare against first crossings read directly from date zero.
    scan = defaultdict(int)
    for z in range(1 << n, 2 << n):
        if z % mod != (2 if mod == 3 else 128):
            continue
        a, b, k, l = z, z+2, 0, 0
        for i in range(1, n+1):
            k, l = k+a%2, l+b%2
            a, b = step(a), step(b)
            q = z >> i
            if not include(i, n, a-q*3**k, b-q*3**l, k, l, "trim"):
                break
        else:
            x, y = (landing(t, floor, deadline) for t in (z, z+2))
            if x and y and x[0] != y[0]:
                scan[x[0], y[0]] += 1
    assert tab == scan
    return len(tab)


if __name__ == "__main__":
    assert __debug__
    for mod in (3, 384):
        for n in (9, 13, 16):
            for test in ("full", "small", "trim"):
                grouped_rows = grouped(n, mod, test)
                assert grouped_rows == direct(n, mod, test)
                if test == "trim":
                    count = compare_landings(n, mod, grouped_rows, 32, 4*n)
                    print('mod', mod, 'bits', n, 'weighted pairs',
                          sum(w for w, _ in grouped_rows.values()),
                          'distinct keys', len(grouped_rows), 'landing rows', count)
    print('18 comparisons of states, multiplicities and witness lists passed.')
