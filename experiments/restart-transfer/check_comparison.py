"""Exact constants and independent examples for the 535-class comparison obstruction."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def first_six():
    # Only the displayed modulus of each early state is needed.
    orbit = [535]
    for _ in range(6):
        orbit.append(shortcut(orbit[-1]))
    assert orbit == [535, 803, 1205, 1808, 904, 452, 226]
    for j, x in enumerate(orbit[:6]):
        modulus = 3**(2+min(j, 3))
        for L in range(6):
            y = (pow(3, L, modulus)*pow(2, -L, modulus)*227-1) % modulus
            assert x % modulus != y


@lru_cache(None)
def projected(h, u):
    if h == 0:
        return set(range(226 << u, 227 << u))
    result = set()
    for d in range(u+1):
        for y in projected(h-1, u-d):
            numerator = (y << (d+1))-1
            if numerator % 3 == 0:
                result.add(numerator//3)
    return result


def integer_part(h):
    # floor(h log_2(3/2)), with a strict inequality for h>0.
    return (3**h).bit_length()-1-h


def constants():
    # Entropy and contraction checks in the final section.
    assert 3**(14*30) < 2**(23*29)
    assert 23**(23*30) < 2**(23*29)*(14**14*9**9)**30
    assert 3**(20*14) < 2**(21*23)
    for h in range(1, 6):
        assert all(not projected(h, u) for u in range(integer_part(h)+1))
    sizes = [len(projected(5, u)) for u in range(13)]
    assert sizes == [0, 0, 0, 0, 1, 1, 1, 7, 15, 33, 64, 131, 265]
    total = F(0)
    for h in range(6, 256):
        E = integer_part(h)
        words = 0
        for u in range(4, E+1):
            core = sizes[u] if u < len(sizes) else 1 << (u-1)
            words += core * comb(h-5+E-u+1, h-4)
        total += F(words, 3**h)
    assert total < F(582, 100000)
    # rho = sqrt(3)/(2 sqrt(2)-1). Check rho < r by squaring twice.
    r = F(948, 1000)
    assert 9*r*r > 3 and (9*r*r-3)**2 > 32*r**4
    assert 3*r**21 < 1
    assert 2*r**256/(1-r) < F(45, 1000000)
    assert total+2*r**256/(1-r) < F(6, 1000)
    print("First 13 sizes", sizes)
    print("Finite sum times 10^9, rounded up", -((-total*10**9)//1))


def examples(count=32768):
    # Direct forward searches from all potential smaller class members.
    targets = {}
    for j in range(count):
        q = endpoint = 226+243*j
        L = 0
        while True:
            assert endpoint not in targets
            targets[endpoint] = (q, L)
            if endpoint % 2 == 0:
                break
            endpoint = shortcut(endpoint)
            L += 1
    hits = Counter()
    for j in range(count):
        x = qprime = 226+243*j
        path = []
        odd_dates = []
        while len(odd_dates) <= 35 and len(path) <= 60:
            if x in targets:
                q, L = targets[x]
                if qprime < q:
                    h = len(odd_dates)-L
                    assert h >= 6
                    offset = odd_dates[-(L+5)]
                    u = len(path)-offset-L-5
                    m = path[offset]
                    m0 = m-((q-226)//243 << (u+5))
                    assert u >= 4 and m0 % 2 == 1
                    if u <= 12:
                        assert m0 in projected(5, u)
                    assert m0 > 0
                    # The final residue determines the index of q modulo 3^h.
                    C, scale = 0, 1
                    for state in path[:offset]:
                        if state % 2:
                            C = 3*C+scale
                        scale *= 2
                    assert scale*m-C == 3**(h-5)*qprime
                    modulus = 3**h
                    idx = ((3**(h-5)*226+C-scale*m0)
                           *pow(scale << (u+5), -1, modulus)) % modulus
                    assert ((q-226)//243) % modulus == idx
                    hits[h] += 1
            if x == 1:
                break
            if x % 2:
                odd_dates.append(len(path))
            path.append(x)
            x = shortcut(x)
    assert hits
    print("Direct search", len(targets), "targets,", sum(hits.values()),
          "meetings, smallest excess", min(hits))


if __name__ == "__main__":
    first_six()
    constants()
    examples()
