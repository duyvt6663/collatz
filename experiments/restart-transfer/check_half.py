"""Check the exact interval lengths, endpoint control and moving bands."""
from fractions import Fraction as Q


def step(x):
    if x % 2:
        return (3*x - 1)//2
    if x % 8 == 0:
        return 9*x//8
    return None


def arc(x):
    # Coordinates in units of 1/5. Work with open intervals.
    return (5*x - 11, 5*x + 1)


def push(interval, parity):
    scale = Q(3, 2) if parity else Q(9, 8)
    a, b = interval
    return (a*scale, b*scale), scale


def scan(depth):
    for residue in [0, 1]:
        centers = [(x-1) % 24 for x in range(24)
                   if x % 3 == residue and step(x) is not None]
        assert sorted(centers) == ([2, 8, 14, 20, 23] if not residue else [0, 6, 12, 15, 18])
        assert len(centers)*12 == 5*24//2
    roots = list(range(3, 12001, 3))
    roots += [121170404662665412828065, 203364080531851927314033]
    live = {x: x for x in roots}
    arcs = {x: (x, arc(x), Q(1)) for x in roots}
    comparisons = 0
    for n in range(depth+1):
        assert live == {u: v[0] for u, v in arcs.items()}
        total = Q(0)
        out = {}
        for u, (x, (a, b), factor) in arcs.items():
            comparisons += 1
            assert (a, b) == arc(x)
            assert arc(u)[0] <= a/factor < b/factor <= arc(u)[1]
            total += (b/factor - a/factor)*factor/12
            if x % 8 in (2, 4, 6):
                continue
            # Intersect with every possible target of the required colour.
            (c, d), r = push((a, b), x % 2)
            for y in range(int(c//5)-2, int(d//5)+4):
                if y % 3 != x % 2:
                    continue
                left, right = arc(y)
                lo, hi = max(c, left), min(d, right)
                if lo < hi:
                    assert u not in out
                    out[u] = (y, (lo, hi), factor*r)
        assert total == len(live)
        if n == 111:
            assert total == 1
        arcs = out
        live = {u: step(x) for u, x in live.items() if step(x) is not None}
    assert not live
    return comparisons


def ties():
    for n in range(81):
        q = 2 if n % 2 == 0 else 10
        y = 2**n*q
        z = 5*y + 6*Q(2, 3)**n
        assert (y+1) % 3 == 0
        for _ in range(n):
            assert y % 2 == 0 and abs(z-5*y) < 6
            y = 3*y//2
            z *= Q(3, 2)
        assert z == 5*y+6 and y % 4 == 2
        wrong = 3*y//2+4
        assert wrong % 6 == 1 and wrong == step(y+1)+3
        assert z*Q(3, 2) == arc(wrong)[0]


def bands():
    checked = 0
    for x in range(2, 100002):
        y = x
        a = b = 0
        while y % 2:
            a += 1
            y = step(y)
        z = y
        while z % 8 == 0:
            b += 1
            z = step(z)
        assert y**5 <= x**8 and z**8 <= y**9 and z**5 <= x**9
        assert 2**a*(y-1) == 3**a*(x-1) and 8**b*z == 9**b*y
        # Inverse identity x = 1 - 1/lambda_a + z/lambda_(a+b).
        assert x == 1 - Q(2, 3)**a + Q(2, 3)**a * Q(8, 9)**b * z
        if z % 2:
            assert b and z % 18 == 9 and x < z
            checked += 1
            k = max(40, (2*x+2)//3)
            assert z <= k*k
    return checked


if __name__ == "__main__":
    ties()
    print("Open intervals:", scan(112), "late ties:", 81, "BA returns:", bands())
