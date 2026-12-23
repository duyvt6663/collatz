"""Integer margins, actual age tests and a finite last-crossing replay."""
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
from random import Random
from runpy import run_path

base = run_path(str(Path(__file__).with_name("check_uniform_rows.py")))
ages, H, threshold = (base[k] for k in ("ages", "H", "threshold"))


def parameters():
    # Verify rho > .6309 and H_2(.6309) < .94999 without rounding.
    assert 3**6309 < 2**10000
    assert 10000**100000 < 2**94999 * 6309**63090 * 3691**36910
    assert F(94999, 100000) + F(1, 2**17) + F(1, 20) < 1
    J, d = 2**34, F(1, 10)
    assert d**2 * F(4, 5) / 4 > F(1, 2**9)
    assert 10**5 * 18 < J // 2**11
    assert d**3 / (1024 * J) > F(1, 2**54)

    # The sparse-count calculation uses d=1/4, epsilon=1/4.
    assert 80**5 < 2**160
    assert 128**128 * 2**2 < 2**16 * 127**127
    assert 16 * F(1, 2**12) < F(1, 128)
    assert F(1, 2**12 * 4 * 80 * 196) > F(1, 2**28)
    assert F(1, 4000 * 2**38) > F(1, 2**50)
    assert F(1, 8000) > F(1, 2**13)
    assert 10**5 * F(2, 2**24) < F(1, 16)
    assert F(1, 2**33 * 2**13 * 2) > F(1, 2**48)


def cutoff(j):
    r = j
    for _ in range(80):
        r = isqrt(r)
    return max(j.bit_length()-1, r)


def events():
    hits = []
    tested = 0
    for j in range(1, 11):
        for label, pop in enumerate(ages["direct"](j, False, Counter())):
            total = sum(F(1, x) for x in pop)
            for x, (_, age, gone) in pop.items():
                if not gone:
                    continue
                b = x.bit_length()-1
                k = sum(3**r <= 2**b for r in range(1, b+1))
                m = max(b // b.bit_length(), b >> 55)
                L = min(m, max(0, H(j, False)-b))
                for P in (0, 1, 5):
                    calc = total.numerator * (1+b)**P << (b+L//20)
                    compare = total.denominator * comb(b, k)
                    assert (calc < compare) == (
                        total * (1+b)**P * (1 << (L//20)) < threshold(b))
                    if age > cutoff(j) and calc < compare:
                        hits.append((label, j, x, P))
                    tested += 1
    assert hits == [(1, 9, x, 0) for x in (31, 47, 63, 71, 91, 103)]
    print("Integer tests", tested, "accepted", hits)


def crossings():
    # A finite admission model with exact weights, including simultaneous
    # departures and fresh admissions. It tests only the charging implication.
    rng = Random(5947)
    h = [0]+[cutoff(j) for j in range(1, 257)]
    assert all(0 <= y-x <= 1 for x, y in zip(h, h[1:]))
    checks = later = 0
    for _ in range(30):
        table = []
        for _ in range(100):
            r = rng.randint(1, 72)
            j = r + rng.randint(0, 64)
            weight = rng.randrange(1, 40)
            table.append((r, j, weight))
        A = [sum(w for r, j, w in table if r <= n <= j) for n in range(138)]
        for level in range(3, max(A)+1, 19):
            n = max(i for i, a in enumerate(A) if a >= level)
            assert all(a <= A[n] for a in A[n:])
            old = [(r, j, w) for r, j, w in table if r <= n <= j and n-r > h[n]]
            assert all(j-r > h[j] for r, j, w in old)
            due = F(sum(w for r, j, w in old), A[n])
            got = sum(F(w, A[j]) for r, j, w in old)
            assert got >= due
            checks += 1
            later += sum(j > n for r, j, w in old)
    assert later > 0
    print("Last crossings", checks, "later contributions", later)


if __name__ == "__main__":
    parameters()
    events()
    crossings()
