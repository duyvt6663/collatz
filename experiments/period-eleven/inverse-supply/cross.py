"""Independent sieve replay by legal inverse gaps at each ternary target."""
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter

D, AGE, CAP = 7, 32, 5
MOD = 3**D
CASES = (
    (128075150086111153822364271206243516370626057461707144674351878890215, 227, 144),
    (4702132308881597429268962420783611920108673445813231, 172, 109),
    (2303086471572631655833236311548522010401775, 145, 92),
)


def direct(y, n):
    k = 0
    for _ in range(n):
        if y & 1:
            k += 1
            y = 3*y + 1
        y >>= 1
    return y, k


# Accelerate the finite odd-input searches by ten binary digits at a time.
BLOCK = [direct(x, 10) for x in range(1024)]


def orbit(x, t):
    a = 0
    while t >= 10:
        q, r = divmod(x, 1024)
        z, k = BLOCK[r]
        x = z + 3**k*q
        a += k
        t -= 10
    y, k = direct(x, t)
    return y, a+k


def incoming(p, J, A, limit):
    Y, k = direct(p, J)
    H = Q((1 << J)*Y, 3**A)
    assert k == A and p < H < Q(1003, 1000)*p
    assert Y > p and 3**A > 2**J and p > 1000*(J+1)
    # A last input below P has 2/3 - 1/(3P) <= w/P < 1.
    # Its corrected height is between w and 1.001 P.
    # Hence slope in [0.65, 1.001] suffices, uniformly on the lifts.
    for k in range(1, A+1):
        for r in range(k, J+1):
            slope = Q((1 << r)*3**(A-k), 1 << J)
            if not Q(65,100) <= slope <= Q(1001,1000):
                continue
            top = int(H*slope)
            for x in range(top - J - 2, top+1):
                if x & 1 and orbit(x, r) == (Y, k):
                    assert slope >= 1 and x >= p
    # The larger-rank argument uses only labels whose whole suffix stays above P.
    labels = []
    for lag in range(limit+1):
        corrected = (1 << lag)*H
        width = Q((1 << lag)*1003*(J+lag), 3000)
        top = int(corrected)
        for x in range(top - int(width), top+1):
            if x & 1 and orbit(x, J+lag) == (Y, A):
                labels.append((lag, x-(p << lag)))
    return labels


@lru_cache(None)
def roots(lag):
    # For a prescribed terminal residue invert only legal gaps. Whenever a
    # first crossing is found, count its residue just once. The remaining
    # stopped paths contribute their tilted weight at rank D or age AGE.
    @lru_cache(None)
    def visit(y, k, n):
        if k == D:
            return False, 3**D*4**(AGE-n), 0
        hit, full = False, 0
        # Every unfinished word has 3^(D-k) possible root residues, hence
        # weight 3^(2k) here to recover 3^k after averaging across roots.
        rest = 3**(2*k)
        for g in range(1, AGE-n+1):
            child, rem = divmod((y << g) - 1, 3)
            if rem:
                continue
            if 3**(k+1) > 2**(lag+n+g):
                hit = True
                continue
            h, f, r = visit(child % 3**(D-k-1), k+1, n+g)
            hit |= h
            full += f
            rest += r
        return hit, full, rest

    entries = [visit(y, 0, 0) for y in range(MOD)]
    rest, rem = divmod(sum(z for _, _, z in entries), MOD)
    assert not rem
    full = [z for _, z, _ in entries]
    assert sum(full)+rest <= 4**AGE
    return {x for x, row in enumerate(entries) if row[0]}, full, rest


def check(p, J, A, limit):
    labels = incoming(p, J, A, limit)
    low = [(lag, z) for lag, z in labels if lag <= CAP]
    # Work with the lift parameter mod 3^D rather than the shifted start.
    candidates = [(p+(u << J)) % MOD for u in range(MOD)]
    free = [x for x in candidates if all(
        ((x << lag)+z) % MOD not in roots(lag)[0] for lag, z in low)]
    err = sum(Q(1,4**lag) for lag,z in labels if lag > CAP)
    for lag, z in low:
        _, full, rest = roots(lag)
        err += Q(rest + sum(full[((x << lag)+z) % MOD] for x in free), 4**(lag+AGE))
    tail = Q(1,3*4**limit) + Q(1003*(J+limit+2),6000*2**limit)
    lower = Q(len(free), MOD)-err-tail
    assert lower > Q({145: 823, 172: 880, 227: 286}[J], 10000)
    print(J, len(labels), sorted(Counter(lag for lag,_ in labels).items()))
    print(len(free), err, tail, lower, float(lower))
    return labels, free, err, tail


if __name__ == "__main__":
    assert __debug__
    for case in CASES:
        check(*case, 11)
