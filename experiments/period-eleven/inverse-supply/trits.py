"""Replay the joint trit estimate. Run python3 -I -B trits.py."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb


def constants():
    # s=6/7. Bound R and squared C by rational arithmetic.
    al, ah = Q("3.28134142"), Q("3.28134143")
    bh = Q("2.19179987")
    tl, th = Q(".10774660"), Q(".10774661")
    assert al**7 < 2**12 < ah**7
    assert 3**5 < bh**7
    assert tl**14 < Q(1, 2**45) < th**14 < Q(1, 8**14)
    r, c = Q(".960751"), Q("4.758")
    assert bh / (al - 1) < r
    assert (1 - 1/ah)**2 * (1 - tl) / (1 - 8*th)**2 < c*c
    h, level = Q("1.003"), Q(503, 512)
    for d, cap in [(40, ".979"), (64, ".375"), (128, ".029"), (256, ".000172")]:
        assert (c*r**d)**7 * (h*h/level)**6 < Q(cap)**7
    assert (c*r**40)**7 * h**12 < Q(".959")**6
    # At s=3/4, R=sqrt(3)/(sqrt(8)-1).
    assert Q("1.732051")**2 > 3 and Q("2.828427")**2 < 8
    assert Q("1.732051") / Q("1.828427") < Q(".948") < r
    print("R < .960751, C < 4.758, minimum below .959 at d=40")


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


@lru_cache(None)
def weights(a):
    """Full exact V_a on all residues by one geometric period."""
    if not a:
        return [Q(1)]
    prev = weights(a - 1)
    m = 3**a
    period = 2 * len(prev)
    assert pow(2, period, m) == 1
    row = []
    for x in range(m):
        y, total = x, Q(0)
        for g in range(1, period + 1):
            y = 2*y % m
            if y % 3 == 1:
                total += prev[(y-1)//3] / 4**g
        row.append(total / (1 - Q(1, 4**period)))
    assert sum(row) * 3**a == 1
    return row


def checks():
    trajectories = shifts = 0
    # Ordinary starts only. Every cutoff d uses one t at all suffix dates.
    for p in range(1, 100, 2):
        z, a = [p], [0]
        while len(a) <= 8 and a[-1] < 5:
            a.append(a[-1] + z[-1] % 2)
            z.append(step(z[-1]))
        j, rank = len(a) - 1, a[-1]
        for d in range(1, rank):
            i = a.index(d)
            trajectories += 1
            stems = set()
            for start in range(1, 2**i, 2):
                x, k = start, 0
                for _ in range(i):
                    k += x % 2
                    x = step(x)
                if k == d:
                    stems.add(x % 3**d)
            assert z[i] % 3**d in stems
            assert len(stems) <= comb(i-1, d-1)
            counts, total = 0, Q(0)
            for t in range(3**d):
                shifts += 1
                # 3^d times the perturbed rational orbit.
                y = 3**d*p + 2**j*t
                old = None
                for n in range(j + 1):
                    assert y == 3**d*z[n] + 3**a[n]*2**(j-n)*t
                    assert n == j or y % 2 == z[n] % 2
                    if n >= i:
                        x, rem = divmod(y, 3**d)
                        assert not rem
                        val = 4**n * weights(a[n])[x % 3**a[n]]
                        if n == i:
                            if x % 3**d in stems:
                                assert val >= 1
                                counts += 1
                        else:
                            assert x == step(prior) and val >= old
                            if z[n-1] % 2:
                                alt = weights(a[n])[(2*x) % 3**a[n]]
                            elif x % 3 == 2:
                                alt = weights(a[n]-1)[((2*x-1)//3) % 3**(a[n]-1)]
                            else:
                                alt = Q(0)
                            assert val - old == 4**(n-1) * alt
                        prior, old = x, val
                    y = (3*y+3**d)//2 if y % 2 else y//2
                total += old
            # Conditioning on the retained low trits gives the exact first moment.
            assert total * 3**d == 4**j * weights(rank-d)[z[j] % 3**(rank-d)]
            assert counts == len(stems)
    print("joint tests, shifts", trajectories, shifts)


if __name__ == "__main__":
    assert __debug__
    constants()
    checks()
