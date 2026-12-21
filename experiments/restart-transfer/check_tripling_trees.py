"""Finite arithmetic and deletion checks for TriplingTrees.md. No failure assumed."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from random import Random


def iterate(x, t):
    h = bits = numerator = 0
    w = x
    for i in range(t):
        if w % 2:
            bits += 1 << i
            h += 1
            numerator = 3*numerator + (1 << i)
            w = (3*w+1)//2
        else:
            w //= 2
    assert (w << t) == 3**h*x + numerator
    assert 0 <= numerator < 3**h << t
    return w, h, bits, numerator


def arithmetic():
    total = 0
    for s in range(1, 5):
        step = 6**s
        for p in range(1, step, 2):
            for e in range(2):
                seen = set()
                for j in range(1 << s):
                    x = p + step*(1000+j)
                    y = x + (step << s)
                    a, k, bits, c = iterate(3**e*x, 2*s)
                    b, h, extra, d = iterate(3**e*y, 2*s)
                    assert (k, bits, c) == (h, extra, d)
                    assert b-a == 3**(s+k+e)
                    seen.add(bits >> s)
                    total += 1
                assert len(seen) == 1 << s
    return total


def tags():
    # Integer-scaled version of the two endpoint interval bounds.
    bound, t = 8, 12
    rows = defaultdict(list)
    for x in range(1, 100000, 2):
        arms = [iterate(3**e*x, t) for e in range(2)]
        if any(num > bound << t for _, _, _, num in arms):
            continue
        e = int(arms[1][1]+1 > arms[0][1])
        v, j = arms[e][:2]
        z, k = arms[1-e][:2]
        rows[e, j, v, k].append((x, z))
    tested = 0
    for (e, j, v, k), pairs in rows.items():
        a, b = zip(*pairs)
        assert (max(a)-min(a))*3**(j+e) <= bound << t
        assert max(b)-min(b) <= 2*bound
        tested += len(pairs) > 1
    assert tested
    return tested


def deletions():
    rng = Random(4847)
    total = 0
    for s, k in [(6, 3), (9, 4), (12, 5), (12, 8)]:
        for B in range(2, s+1):
            words = [frozenset(w) for w in combinations(range(s), k)]
            words += rng.choices(words, k=len(words)//2)
            rng.shuffle(words)
            # Deletions via other records may occur arbitrarily. Charge every
            # eligible word when it is removed, regardless of previous charges.
            live = Counter(words)
            thin, small, local = set(), set(), set()
            charged = set()
            cap = (s+B-1)//B
            for w in words:
                if len(live)*B < comb(s, k):
                    thin.add(w)
                else:
                    bad = 0
                    for i in w:
                        u = w-{i}
                        vacant = [j for j in range(s) if j not in u and u|{j} in live]
                        if len(vacant) <= cap:
                            small.add((w, i))
                        elif not any(0 < abs(i-j) < B for j in vacant):
                            local.add((w, i))
                        else:
                            continue
                        bad += 1
                    if 2*bad >= k:
                        charged.add(w)
                live[w] -= 1
                if not live[w]:
                    del live[w]
                total += 1
            assert len(thin)*B <= comb(s, k)
            assert max(len(small), len(local)) <= cap*comb(s, k-1)
            assert len(charged)*k <= 2*(len(small)+len(local))
    return total


if __name__ == '__main__':
    assert __debug__
    print(arithmetic(), 'middle-word lift checks')
    print(tags(), 'nontrivial endpoint groups')
    print(deletions(), 'deletions checked')
