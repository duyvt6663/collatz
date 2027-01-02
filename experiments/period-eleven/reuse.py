"""Exact finite checks for reducing a pair of Collatz endpoints to gap one."""

from itertools import combinations, islice
from fractions import Fraction


def numerators(n, k):
    """Forward numerators in (3**k * y + F) / 2**n."""
    weights = [3 ** (k - i - 1) for i in range(k)]
    return {sum(w << e for w, e in zip(weights, odds))
            for odds in combinations(range(n), k)}


def missing_gaps(F, M, K):
    """Return exactly the gaps D mod K with M*D absent from F-F mod K."""
    residues = {f % K for f in F}
    bits = 0
    for a in residues:
        bits |= 1 << a
    diffs = 0
    for b in residues:
        diffs |= bits << (K - b)  # position K+a-b
    mask = (1 << K) - 1
    missing = mask & ~(diffs | (diffs >> K))
    inverse = pow(M, -1, K)
    while missing:
        low = missing & -missing
        yield (low.bit_length() - 1) * inverse % K
        missing ^= low


def check_small(F, M, K, limit):
    for D in range(2, limit + 1):
        # Try the nearest nine positive integers to M*D/K below D,
        # and allow crossing to -1, i.e. swapping the two paths.
        candidates = sorted(range(1, D), key=lambda d: abs(d * K - M * D))[:9]
        candidates.append(-1)
        assert any(f + M * D - K * d in F for d in candidates for f in F), D


def check_large(F, M, K, limit):
    # For every compatible difference s and D > limit, the new gap
    # d=(M*D+s)/K satisfies 0<d and d-limit <= (M/K)*(D-limit).
    bound = max(F) - min(F)
    assert bound < (limit + 1) * M
    assert bound <= limit * (K - M)


def check_19_22():
    M, K = 2**19, 3**13
    F = numerators(19, 13)
    gaps = list(missing_gaps(F, M, K))
    assert len(gaps) == 214
    check_large(F, M, K, 600)
    check_small(F, M, K, 600)
    M2, K2 = 2**22, 3**15
    F2 = numerators(22, 15)
    check_large(F2, M2, K2, 600)
    R2 = {f % K2 for f in F2}
    for gap in gaps:
        for D in range(gap, K2, K):
            shift = M2 * D % K2
            matches = (f for f in R2 if (f + shift) % K2 in R2)
            assert len(list(islice(matches, 3))) == 3, D
    print("19/13 exceptions, 22/15 lifts with >=3 classes, small gaps checked",
          len(gaps), 9*len(gaps), 600)


# Both words are in forward order. F is the first centered numerator.
# k = rank before padding, d = mean number of even steps, j = v_3(F),
# K = rank after padding, a = low five trits of the normalized endpoint.
ROWS = [
    # first        second           F    k  d  j  K  a
    ("00011",     "1010000",        63, 2, 4, 2, 5,  47),
    ("001101",    "10110000",      129, 3, 4, 1, 7, 185),
    ("0001101",   "101000100",     285, 3, 5, 1, 7,  32),
    ("00111001",  "1011010000",    531, 4, 5, 2, 7, 158),
    ("00110101",  "1011000100",    579, 4, 5, 1, 8, 209),
    ("001111100", "10110110000",  1113, 5, 5, 1, 9, 131),
]
S = 3**5


def centered(word):
    """On C = x + 1 a forward word gives (3**k * C + F) / 2**n."""
    f = k = 0
    for i, bit in enumerate(word):
        if bit == "1":
            f *= 3
            k += 1
        else:
            assert bit == "0"
            f += 2**i
    return k, f


def reverse(endpoint, word):
    """Reverse on ordinary positive x, checking every step."""
    for bit in reversed(word):
        if bit == "0":
            endpoint *= 2
        else:
            endpoint, rem = divmod(2*endpoint - 1, 3)
            assert rem == 0 and endpoint % 2 == 1
        assert endpoint > 0
    return endpoint


def anchor():
    # Reverse from x+1 and x. The centered inputs are U and 2U
    # for U=(32*x+1)/9. One choice mod 3**7 makes U=S*V.
    assert centered("00011") == (2, 63)
    assert centered("101000") == (2, 62)
    for t in range(3):
        x = (-pow(32, -1, 9*S)) % (9*S) + 9*S*t
        v, rem = divmod(32*x+1, 9*S)
        assert rem == 0
        assert reverse(x+1, "00011")+1 == S*v
        assert reverse(x, "101000")+1 == 2*S*v


def swaps():
    # Current unordered centered pair is {S*V, 2*S*V}.
    # A single common odd step uses V = 0 mod 3 and replaces V by 2*V/3.
    choices = [(1, 0)]
    residues = set()
    for first, second, f, k, d, j, K, a in ROWS:
        assert centered(first) == (k, f)
        assert centered(second) == (k, 2*f)
        assert f % 3**j == 0 and (f // 3**j) % 3
        # Pad at the forward end, i.e. take these common odds first in reverse.
        first += "1" * (5-j)
        second += "1" * (5-j)
        b = f // 3**j
        assert centered(first) == (K, S*b)
        assert centered(second) == (K, 2*S*b)
        assert len(first) == K+d-1 and len(second) == K+d+1
        # From 2*S*V and S*V respectively, recover S*W and 2*S*W
        # with W=(2**(K+d)*V-b)/3**K. The slope on free lifts is a unit.
        scale = 2**(K+d)
        r = b * pow(scale, -1, 3**K) % 3**K
        assert K >= 5 and r % S == a and a % 3 and a not in residues
        residues.add(a)
        for t in range(3):
            v = r + 3**K*t
            w, rem = divmod(scale*v-b, 3**K)
            assert rem == 0 and w == (scale*r-b)//3**K + scale*t
            assert reverse(2*S*v-1, first)+1 == S*w
            assert reverse(S*v-1, second)+1 == 2*S*w
        choices.append((K, d))
    print("Disjoint swap residues mod 243:", sorted(residues))
    return choices


def weight_floor(k, d, scale):
    # For t=1353/500 the 500th power of each tilted weight
    # 3**(-k) * (3**k/2**(k+d))**t is rational.
    num = scale**500 * 3**(853*k)
    den = 2**(1353*(k+d))
    lo, hi = 0, 2*scale
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**500 * den <= num:
            lo = mid
        else:
            hi = mid
    assert lo**500 * den <= num < (lo+1)**500 * den
    return lo


def tilted(choices):
    scale = 10**10
    floors = [weight_floor(k, d, scale) for k, d in choices]
    total = sum(floors)
    assert total > scale
    # beta = log_2(3)-1 > 29/50. Certify mean log2 gain > 0.57
    # after normalizing the exact weights by their sum.
    assert 3**50 > 2**79
    drift = 0
    for (k, d), w in zip(choices, floors):
        g = 29*k - 50*d
        drift += min(g*w, g*(w+1))
    assert 2*drift > 57*(total+len(floors))
    assert 32*Fraction(1353, 500) == Fraction("86.592")
    print("Tilted mass at 32t=86.592 is at least", total, "/", scale)
    print("Normalized mean log2 gain exceeds 0.57")


def rates():
    # Exact certification that both rates (k*alpha-b)/(k*alpha-n)
    # are less than 6421/500. Here b is the log2 branch count used.
    for n, k, b in [(19, 13, 0), (22, 15, 1)]:
        assert 3**((6421-500)*k) > 2**(6421*n - 500*b)

    assert 10 * 16**256 < 9 * 15**256 * 2**24
    assert 3**152 > 2**240 and 3**156 < 2**248
    assert Fraction(31*1353+6421, 500) == Fraction("96.728")


def step(x):
    return (3*x + 1)//2 if x & 1 else x//2


def ordinary(word):
    k, f = centered(word)
    return 3**k + f - 2**len(word)


def catalog(n, k):
    out = {}
    for inds in combinations(range(n), k):
        word = ['0'] * n
        for i in inds:
            word[i] = '1'
        word = ''.join(word)
        out[ordinary(word)] = word
    return out


def example():
    # Use the first exceptional gap above 600, then a mixture of all
    # six swaps and single odds. Construct a full shift in each direction.
    table = catalog(19, 13)
    fallback = catalog(22, 15)
    R = {f % 3**13 for f in table}
    P = next(d for d in range(601, 3**13 + 601)
             if d % 6 in (1, 5) and not any((f + (d << 19)) % 3**13 in R for f in R))
    m = (2*P).bit_length()
    h = 256*m
    d = 200*h
    gap = P
    words = ['', '']
    order = [0, 1]
    first = True
    while gap > 1:
        for n, k, tab in [(19, 13, table), (22, 15, fallback)]:
            K = 3**k
            by_residue = {}
            for g in tab:
                by_residue.setdefault(g % K, []).append(g)
            found = next(((f, g) for f in tab
                          for g in by_residue.get((f + (gap << n)) % K, [])
                          if 0 < abs(f + (gap << n) - g) < K*gap), None)
            if found:
                break
        assert found and (not first or n == 22)
        first = False
        f, g = found
        gap, rem = divmod(f + (gap << n) - g, K)
        assert not rem
        for i, a in zip(order, (f, g)):
            words[i] = tab[a] + words[i]
        if gap < 0:
            order.reverse()
            gap = -gap
    # order gives the larger, then smaller centered predecessor.
    for i, w in zip(order, ("101000", "00011")):
        words[i] = w + words[i]
    for left, right, _, _, _, j, _, _ in ROWS:
        for i, w in zip(order, (left, right)):
            words[i] = "11" + w + "1"*(5-j) + words[i]
        order.reverse()
    for i in range(2):
        words[i] = "1"*(60*m) + words[i]
    rank = words[0].count("1")
    K = 3**rank
    assert words[1].count("1") == rank
    assert abs(len(words[0]) - len(words[1])) == 1
    assert max(map(len, words)) + h <= 96*h
    # Hold five more trits to keep the final S-divisibility too.
    mod = K*S
    residues = []
    for p, w in zip((P, 2*P), words):
        residues.append(((ordinary(w)-K-(p << len(w))) *
                         pow(2, -h-len(w), mod)) % mod)
    assert residues[0] == residues[1]
    r = residues[0]
    start = 1 << (d-h)
    low = start + (r-start) % mod
    high = 2*start - 1 - (2*start - 1 - r) % mod
    assert start <= low < high < 2*start
    for u in (low, high):
        roots = []
        for p, w in zip((P, 2*P), words):
            X = (u << h) + p
            y = reverse(X, w)
            assert 0 < y <= 1 << (d-32*m)
            roots.append(y+1)
            assert (y+1) % S == 0
            for bit in w:
                assert (y & 1) == int(bit)
                y = step(y)
            assert y == X
        assert roots[order[0]] == 2*roots[order[1]]
    print("Mixed example P, m, rank, lengths, shifts:", P, m, rank,
          list(map(len, words)), 2)


def first_drop(p, h, U, u):
    extra = u << h
    for j in range(h+1):
        if p + extra <= U:
            assert p == 1
            return j, extra
        extra = (extra * (3 if p % 2 else 1)) // 2
        p = step(p)
    raise ValueError("missing descent")


def lags():
    counts = {3: 0, 5: 0}
    for m in (2, 3):
        h = 256*m
        d = 200*h
        U = 1 << (d-32*m)
        for p in (1, 3, 27, 97):
            for i in range(16):
                u = (16+i) << (d-h-4)
                j, q = first_drop(p, h, U, u)
                l, _ = first_drop(2*p, h, U, u)
                assert 3*(U-1) < 4*q <= 4*(U-1)
                assert j-l == (5 if 32*q <= 27*(U-1) else 3)
                counts[j-l] += 1
    assert all(counts.values())
    print("Direct descent lag counts:", counts)


def base_cases():
    for p in range(1, 29):
        x = p
        for _ in range(128):
            if x == 1:
                break
            x = step(x)
        assert x == 1
    assert Fraction(9, 512) > Fraction(1, 58)
    assert (1+Fraction(1, 2**8))**3 < 1 + Fraction(1, 2)
    print("Base cases through 28 and lag threshold passed")


def matched_contacts():
    """Compare the first matched-rank dates and all their repetitions."""
    seen = {}
    starts = range(1, 65)
    limit = 72
    paths = {}
    for v in starts:
        x, rank = v, 0
        path = {}
        for r in range(limit + 1):
            assert (x, rank) not in path
            path[x, rank] = r
            rank += x % 2
            x = step(x)
        paths[v] = path
    tested = 0
    for p in starts:
        for v in starts:
            for tag, j in paths[p].items():
                if tag not in paths[v]:
                    continue
                r = paths[v][tag]
                j0, r0 = seen.setdefault((p, v), (j, r))
                assert r-r0 == j-j0 >= 0
                # Check the shared lift at the earlier date and at contact.
                if j > j0 and (j-j0) % 12 == 0:
                    x = v + (7 << (limit+r-j))
                    for _ in range(r0):
                        x = step(x)
                    z, a = next(t for t, i in paths[p].items() if i == j0)
                    assert x == z + (3**a * 7 << (limit-j0))
                    for _ in range(j-j0):
                        x = step(x)
                    assert x == tag[0] + (3**tag[1] * 7 << (limit-j))
                    tested += 1
    print("Restored pairs and repeated lift checks:", len(seen), tested)



if __name__ == "__main__":
    check_19_22()
    anchor()
    tilted(swaps())
    rates()
    example()
    lags()
    matched_contacts()
    base_cases()
