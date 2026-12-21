"""Finite-prefix checks of the endpoint comparisons. Python 3.8+, no packages."""
from collections import Counter
from itertools import product
from random import Random

rows = {"A": (2, 3, 1), "B": (8, 9, 0)}
counts = Counter()
digits = set()


def check(word):
    # Lift the prescribed word and invert from its terminal base. This
    # constructs a genuine integer prefix without postulating an infinite one.
    P, C = [27], [27]
    y = 13
    for row in word:
        w, f, a = rows[row]
        digit = (a-y)*pow(P[-1], -1, w) % w
        y = (f*(y+digit*P[-1])-a)//w
        P.append(f*P[-1])
        C.append(w*C[-1])
    n = len(word)
    x = [0]*n + [y]
    for t in reversed(range(n)):
        w, f, a = rows[word[t]]
        x[t], rem = divmod(w*x[t+1]+a, f)
        assert rem == 0 and x[t] % w == a
    u = (2*x[0]+1)//3
    assert u % 18 == 9 and 3*u == 2*x[0]+1
    counts["prefixes"] += 1

    for d in range(n):
        if d and word[max(0,d-2):d] != "BA":
            continue
        m = P[d]//27
        assert x[d] % 27 == 13
        for t in range(d, n):
            w, f, a = rows[word[t]]
            Q = P[t]//m
            k, b = divmod(x[t], Q)
            z = x[t+1] % (f*Q)
            hit = 24*abs(z-f*b) >= f*Q
            digits.add((word[t], k % w))
            for N in sorted({t, (t+n)//2, n}):
                U, T = m*C[N]*x[N], C[t]*P[N]
                assert U//T == k
                diff = 24*abs(w*(U % T) - U % (w*T))
                assert diff != w*T and (diff > w*T) == hit
                if k == 0:
                    cut = (12 if a else 21)*U
                    assert cut != T and (cut > T) == hit
                counts["jump" if hit else "quiet"] += 1
                counts["zero" if k == 0 else "positive"] += 1
                counts["restart" if d else "root"] += 1


if __name__ == "__main__":
    for size in range(1, 12):
        for letters in product("AB", repeat=size):
            check("".join(letters))
    rng = Random(3901)
    for _ in range(40):
        check("".join(rng.choice("AB") for _ in range(128)))
    assert len(digits) == 10 and min(counts.values()) > 0
    print("All ten row-digit pairs checked.", dict(counts))
