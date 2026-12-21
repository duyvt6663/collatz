"""Exact, finite checks of the weighted-sum criterion. Python 3.8+, no packages."""
from collections import Counter
from itertools import product
from random import Random

rows = {"A": (3, 2, 1), "B": (9, 8, 0)}
counts = Counter()


def affine(word):
    m = v = 1
    c = 0
    for row in word:
        f, w, d = rows[row]
        c = f*c + d*v
        m *= f
        v *= w
    return m, v, c


def lift(word, thirds=False, negative=False):
    # Construct an actual finite orbit by solving the width congruence.
    # For thirds put x_1=3 mod 9, so x_0=8*x_1/9 is not integral.
    m, v, c = affine(word[thirds:])
    if thirds:
        x = 3 + 9*((c-3*m)*pow(9*m, -1, v) % v)
        z = [8*(x//3), 3*x]
    else:
        x = 2 + ((c-2*m)*pow(m, -1, v) % v)
        z = [3*(x-3*v if negative else x)]
    for row in word[thirds:]:
        f, w, d = rows[row]
        nxt, rem = divmod(f*z[-1]-3*d, w)
        assert rem == 0
        z.append(nxt)
    return z


def consistent(word, r, T):
    for i, row in enumerate(word):
        f, w, d = rows[row]
        if (f*r[i]-w*r[i+1]-d) % (4*T):
            return False
    return True


def scores(r, T):
    # Retain multiplicities, even when different choices give the same sum.
    values = [0]
    for x in r:
        values = [a+c*x for c in range(5) for a in values]
    counts["choices"] += len(values)
    return [a % (4*T) for a in values]


def check(word, r, T, H, values, expected=None):
    n = len(word)
    assert H >= 1 and (15*(n+1)+54)*H < T and consistent(word, r, T)
    passed = sum(0 < s <= H for s in values)
    if expected is not None:
        assert passed == expected
    if passed < 5**n:
        counts["sparse"] += 1
        return
    counts["dense"] += 1
    counts["equality"] += int(passed == 5**n)
    z = [(3*x+T//2) % T - T//2 for x in r]
    assert T > 6*H and all(0 < a <= 3*H for a in z)
    for i, row in enumerate(word):
        f, w, d = rows[row]
        assert f*z[i] == w*z[i+1]+3*d
    if word[0] == "B":
        assert all(a % 3 == 0 for a in z[1:])
        x = [a//3 for a in z[1:]]
        for i, row in enumerate(word[1:]):
            f, w, d = rows[row]
            assert x[i] % w == d and f*x[i] == w*x[i+1]+d
        m, v, _ = affine(word)
        B = (H*v+m-1)//m
        assert 3 <= x[0] <= 2*(B+1) and x[0] % 3 == 0
        counts["dense B"] += 1
        counts["thirds"] += int(z[0] % 3 != 0)
    if T % 3 == 0:
        assert z[0] % 3 == 0


def examples(word, mode):
    n = len(word)
    thirds = mode in ("thirds", "mixed")
    z = lift(word, thirds, mode == "negative")
    m, v, _ = affine(word)
    H = (12*abs(z[0])*m+v-1)//v
    T = (15*(n+1)+54)*H + (3 if mode == "integer" else 1)
    Q = 4*T
    r = [a*pow(3, -1, Q) % Q if thirds else a//3 % Q for a in z]
    if mode in ("half", "mixed"):
        r[-1] = (r[-1]+Q//2) % Q
    values = scores(r, T)
    # Only c_0 divisible by 3 cancels the third, and only an even final
    # coefficient cancels a half. The empty choice is always excluded.
    expected = (2 if thirds else 5)*(3 if mode in ("half", "mixed") else 5)*5**(n-1)-1
    check(word, r, T, H, values, 0 if mode == "negative" else expected)
    if mode == "integer":
        counts["ordinary"] += 1
        if word[0] == "B":
            threshold = sorted(values)[5**n+1]
            assert 1 < threshold <= H
            check(word, r, T, threshold-1, values)
            check(word, r, T, threshold, values)


def fixed_cap(n):
    # Collect the last n coefficients by their sum, keeping exact multiplicity.
    word = "B"+"A"*(n-1)
    H = 4*(n+1)
    T = 9*(15*(n+1)+54)*H+1
    r = [8*pow(9, -1, 4*T) % (4*T)]+[1]*n
    m, v, _ = affine(word)
    assert consistent(word, r, T) and H*v <= m and 9*H < 4*T
    ways = [1]
    for _ in range(n):
        nxt = [0]*(len(ways)+4)
        for a, count in enumerate(ways):
            for c in range(5):
                nxt[a+c] += count
        ways = nxt
    assert sum(ways) == 5**n
    passed = sum(count for c in range(5) for a, count in enumerate(ways)
                 if 0 < (c*r[0]+a) % (4*T) <= H)
    assert passed == 5**n-1
    assert all((x-1) % 2**(n-1) for x in (3, 4))


def sharp(q):
    # For q>0 check the algebraic certificate without enumerating 5^(q+9) choices.
    word = "BAABBABA"
    assert pow(9, q, 65536) == 1
    m, v, _ = affine(word)
    H, B = 20000*9**q, 2500*8**q
    n = q+len(word)
    T = (15*(n+1)+54)*H+1
    assert H*v*8**q <= B*m*9**q and T % 5 and 5*H < 4*T
    y = [584*9**q]
    for row in word:
        f, w, d = rows[row]
        a, rem = divmod(f*y[-1]-5*d, w)
        assert not rem
        y.append(a)
    total = sum(y)+8*584*(9**q-8**q)
    assert 4*total < 5*H
    m, v, c = affine(word[1:])
    assert (m, v, c) == (59049, 8192, 43813)
    assert c*pow(m*9**q, -1, v) % v == 6685
    assert 6685*8**q > 2*(B+1)
    if q == 0:
        r = [a*pow(5, -1, 4*T) % (4*T) for a in y]
        assert consistent(word, r, T)
        # Enumerate the short example in two halves to keep memory bounded.
        left = scores(r[:4], T)
        right = scores(r[4:], T)
        counts["choices"] += len(left)*len(right)-len(left)-len(right)
        assert sum(0 < (a+b) % (4*T) <= H for a in left for b in right) == 5**n-1
        counts["sparse"] += 1



def cycle(q):
    # Count mod-11 weighted sums by exact convolution, not by enumeration.
    assert q % 5 == 1
    n = 44*q-1
    H = 4*(n+1)
    T = 11*(15*(n+1)+54)*H+1
    word = "BA"*(22*q-1)+"B"
    m, v, _ = affine(word)
    assert H*v <= m and 11*H < 4*T
    r = [a*pow(11, -1, 4*T) % (4*T) for a in [8, 9]*(22*q)]
    assert consistent(word, r, T)
    ways = [1]+[0]*10
    for i, a in enumerate([8, 9]*(22*q), 1):
        ways = [sum(ways[(j-c*a) % 11] for c in range(5)) for j in range(11)]
        if i == 22*q:
            half = ways
            assert half == [half[-j] for j in range(11)] and sum(half) % 11 == 3
    assert ways[0] == sum(a*a for a in half)
    assert 11*(ways[0]-1) > 5**(n+1)


if __name__ == "__main__":
    rng = Random(4259)
    for n in range(1, 7):
        for letters in product("AB", repeat=n):
            word = "".join(letters)
            examples(word, "integer")
            if word[0] == "B":
                for mode in ("thirds", "half", "mixed", "negative"):
                    examples(word, mode)
                # An arbitrary terminal residue, then solve backwards modulo Q.
                T = (15*(n+1)+54)*100+1
                r = [rng.randrange(4*T)]
                for row in reversed(word):
                    f, w, d = rows[row]
                    r.append((w*r[-1]+d)*pow(f, -1, 4*T) % (4*T))
                r.reverse()
                check(word, r, T, 100, scores(r, T))

    T = 1009
    r = [8*pow(3, -1, 4*T) % (4*T), 3]
    values = scores(r, T)
    check("B", r, T, 11, values, 5)
    check("B", r, T, 12, values, 6)
    # Incorrect recurrence despite many small sums, and negative data
    # passing only after dropping the room condition.
    assert not consistent("B", [1, 1], 673)
    assert sum(0 < a <= 8 for a in scores([1, 1], 673)) == 24
    assert consistent("B", [-8, -9], 10)
    assert sum(0 < a <= 39 for a in scores([-8, -9], 10)) > 5
    for n in (12, 32, 64):
        fixed_cap(n)
    sharp(0)
    sharp(8192)
    for q in (1, 6, 11):
        cycle(q)
    print(dict(counts), "plus three fixed-point and three cycle convolutions")
