"""Exact checks for the local weights and decomposition in Weights.md."""
from fractions import Fraction as Q
from itertools import product


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def norm_product(t):
    """Product over infinity, two and three. Denominator supported on 2,3."""
    assert t
    m, d = abs(t.numerator), t.denominator
    for p in (2, 3):
        d //= p**valuation(d, p)
        m //= p**valuation(m, p)
    assert d == 1
    return m


def affine(rows):
    # F_rows(u) = (m*u-c)/w
    m, w, c = 1, 1, 0
    for r in rows:
        if r == "A":
            m, w, c = 3*m, 2*w, 3*c+w
        else:
            m, w, c = 9*m, 8*w, 9*c
    assert 0 <= c <= m-w
    return m, w, c


def trajectory(rows):
    m, w, c = affine(rows)
    x = (c*pow(m, -1, w)) % w + w
    values = [x]
    scale = [Q(1)]
    for r in rows:
        a, b, d = affine(r)
        assert (a*values[-1]-d) % b == 0
        values.append((a*values[-1]-d)//b)
        scale.append(scale[-1]*Q(a, b))
    assert values[-1]*w == m*x-c
    return values, scale


def decompose(rows):
    # A pair is the entire B run followed by the entire A run.
    for i in range(1, len(rows)):
        if rows[i-1:i+1] != "BA":
            continue
        low, high = i-1, i+1
        while low > 0 and rows[low-1] == "B":
            low -= 1
        while high < len(rows) and rows[high] == "A":
            high += 1
        yield low, i, high


def check(rows):
    v, scale = trajectory(rows)
    # Every segment including empty ones and truncated pairs of runs.
    for j, y in enumerate(v):
        for i in range(j+1):
            x = v[i]
            ratio = scale[j]/scale[i]
            assert ratio*(x-1) <= y-1
            assert x == -((-y)//ratio) == 1+(y-1)//ratio
    pairs = list(decompose(rows))
    for low, i, high in pairs:
        x = v[i]
        assert x % 18 == 9
        a, b = valuation(x-1, 2), valuation(x, 3)//2
        assert b >= i-low and a >= high-i
        assert low == 0 or b == i-low
        assert high == len(rows) or a == high-i
        assert Q(v[high], v[low]) <= scale[high]/scale[low] <= Q(3, 2)**a*Q(9, 8)**b
    m, w, _ = affine(rows)
    for mask in range(1 << len(pairs)):
        retained = [False]*len(rows)
        for j, (low, _, high) in enumerate(pairs):
            if (mask >> j) & 1:
                retained[low:high] = [True]*(high-low)
        ms, ws, s, terms = 1, 1, 0, []
        while s < len(rows):
            t = s+1
            while t < len(rows) and retained[t] == retained[s] and (
                retained[s] or rows[t] == rows[s]
            ):
                t += 1
            if retained[s]:
                a, b, c = affine(rows[s:t])
                ms *= a
                ws *= b
                terms.append(Q(c, a)/scale[s])
            elif rows[s] == "A":
                terms.extend((1/scale[s], -1/scale[t]))
            s = t
        assert sum(terms)+Q(w*v[-1], m) == v[0]
        local = 1
        for r in terms:
            assert abs(r) <= 1
            if r:
                local *= norm_product(r)
        assert local <= ms
        assert (m//ms)**5 <= (w//ws)**8
    return len(pairs), 1 << len(pairs)


if __name__ == "__main__":
    assert 3**323 < 2**512  # (8/5-beta)/beta > 3/320
    words = pairs = masks = 0
    for n in range(1, 10):
        for row in product("AB", repeat=n):
            a, b = check("".join(row))
            words += 1
            pairs += a
            masks += b
    print("Return weights:", words, "words,", pairs, "pairs,", masks, "deletion patterns")
