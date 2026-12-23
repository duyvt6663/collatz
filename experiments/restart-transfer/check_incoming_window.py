"""Integer margins, forward chains, and incoming segments before a first landing."""
from collections import Counter
from functools import lru_cache
from math import lcm


def step(x, sign):
    return (3*x+sign)//2 if x % 2 else x//2


def margins():
    # H2(k/n) < j/2000 without logs.
    for k, n, j in [(123, 200, 1923), (609, 1000, 1931),
                    (6309, 10000, 1900), (3, 5, 1942)]:
        b = lcm(n, 2000)
        assert n**b < (k**(k*(b//n))*(n-k)**((n-k)*(b//n)) << (j*(b//2000)))
    assert 2*9863-10000 < 9730
    assert 9863*9655 < 9530*10000
    assert 10115*9500 < 9610*10000
    assert 3**200 < 2**317 and 3**6309 < 2**10000
    assert 609*317 < 9655*20 and 115*200 + 615*3170 < 9863*200
    assert (3*16+1)**3 < 2**5*16**3
    assert 2**5*3**60 >= 2**100
    assert 2**5*15**2 > 3**3*16**2
    assert 256*29*(200*5-317*3) > 1000*3*117
    assert 978*971*10 < 9498*1000 and 978*29 > 28300
    assert 3**631 > 2**1000 and 1000**10000 > 2**9498*631**6310*369**3690
    a, b = 200000, 316993
    assert 3**a < 2**b
    assert 10**5*(5*a-3*b) > 12255*(2*a)
    assert 10**4*5*a > 7402*(5*a+3*(b-a))


def chains(sign):
    # Stop when the next state is already covered. Trim independently
    # on each chain, including very short chains.
    seen, paths = set(), []
    for x in range(3, 5000, 11):
        path = []
        while x not in seen:
            seen.add(x)
            path.append(x)
            x = step(x, sign)
            assert len(path) < 10000
        paths.append(path)
    pairs = 0
    for n in (1, 5, 13, 36, 51):
        trimmed = {p[i]: p[i+n] for p in paths for i in range(len(p)-n)}
        assert len(trimmed) == len(set(trimmed.values()))
        for V in (2, 12, 47, 600, 9000):
            images = set()
            for v in range(1, V+1):
                a = v
                for _ in range(n):
                    a = step(a, sign)
                images.add(a)
                if v in trimmed:
                    assert trimmed[v] == a
                    pairs += 1
            assert sum(x <= V for x in seen) <= n*len(paths)+len(images)
    for n in range(14):
        mult = 0
        for x in range(1, 2**n+1):
            k, a = 0, x
            for _ in range(n):
                k += a % 2
                a = step(a, sign)
            mult += 3**k
            assert abs(2**n*a - 3**k*x) <= 3**n
        assert mult == 4**n
    return pairs


def arrivals(sign, A, B):
    # q=3/5. A=0 uses the original strict landing. A small floor keeps
    # a real cycle of the minus map above the floor.
    M = 16

    @lru_cache(None)
    def jump(u):
        if u <= M:
            return 0
        limit = ((u**A).bit_length()-1)//B if A else 50*u.bit_length()
        y, k = u, 0
        for t in range(1, limit+1):
            k += y % 2
            y = step(y, sign)
            if 5*k <= 3*t:
                return t
            if y <= M:
                break
        return 0

    result = Counter()
    for x in range(1, 4097):
        sites, counts = [x], [0]
        cuts = [0]
        while n := jump(sites[-1]):
            u = sites[-1]
            for _ in range(n):
                v = sites[-1]
                assert jump(v)
                counts.append(counts[-1]+v % 2)
                sites.append(step(v, sign))
            assert sites[-1] < u
            cuts.append(len(sites)-1)
        H = len(sites)-1
        assert len(sites) == len(set(sites))
        result["jumps"] += len(cuts)-1
        scores = [5*k-3*i for i, k in enumerate(counts)]
        assert scores[H] == min(scores)
        l = 0
        for j, v in enumerate(sites[:-1]):
            if scores[j] <= scores[l]:
                l = j
            assert l in cuts and scores[j] >= scores[l] >= scores[H]
            u = sites[l]
            k, t = counts[j]-counts[l], j-l
            s = t-k
            a = 5*k-3*t
            assert 0 <= a <= scores[j]-scores[H]
            assert 2*k == a+3*s and 2*t == a+5*s
            assert (3**k)**2 * (2**a*32**s) == (2**t)**2 * (3**a*27**s)
            assert 2**(scores[j]-scores[H]) <= v**3
            assert jump(u) > t and 5*k <= 3*jump(u)
            width = sign*((v << t)-3**k*u)
            assert 0 <= width and width**2*27**s <= 16**2*32**s*9**k
            # Telescoping correction on the entire incoming word.
            mass = sum((3**(counts[j]-counts[i])) << i
                       for i in range(j) if sites[i] % 2)
            assert mass == 3*sign*((v << j) - 3**counts[j]*x)
            if sign == 1 and A == B:
                assert 3**k <= v
            result["visits"] += 1
            result["internal"] += t > 0
        if sign == -1:
            z = sites[-1]
            for _ in range(11):
                z = step(z, sign)
            result["periodic"] += sites[-1] > M and z == sites[-1]
    assert result["internal"] and (sign == 1 or result["periodic"])
    return result


if __name__ == "__main__":
    margins()
    print("integer margins passed")
    total = Counter()
    for direction in (1, -1):
        print("trimmed", direction, chains(direction))
        for num, den in ((0, 1), (1, 1), (3, 2), (20, 1)):
            replay = arrivals(direction, num, den)
            print(direction, num, den, replay)
            total.update(replay)
    print("total", total)
