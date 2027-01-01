"""Finite first-crossing checks on actual translated shortcut intervals.

Small runs use d=3. No inference of permanent failure from finite data.
"""

from collections import defaultdict
from math import comb


def constants():
    # q log2(3) < .99996 and 1-H_2(q) > .05001 for q = 6309/10000.
    assert 3**63090 < 2**99996
    assert 99996 * 32768 < 100000 * 32767
    assert 6309**63090 * 3691**36910 * 2**94999 > 10000**100000
    assert 5001 * 20 > 100000
    for n in range(1, 121):
        b = (n + 32767) // 32768
        ranks = [j for j in range(n+1) if 3**j > 1 << (n-b)]
        j0 = min(ranks)
        num = sum(comb(n, j) for j in ranks)
        # Binomial tail and Markov bound at its first failing rank.
        assert j0*10000 > 6309*n-10000
        assert num * 6309**j0 * 3691**(n-j0) <= 10000**n
    print("logarithm and entropy bounds passed, 120 exact binomial tails")


def walk(x, steps):
    z, j, a, word = x, 0, 0, 0
    for t in range(steps + 1):
        assert (z << t) == 3**j*x + a
        yield z, j, a, word
        bit = z & 1
        z = (3**bit * z + bit) // 2
        j += bit
        a = 3**bit * a + (bit << t)
        word += bit << t


def example(P, stride):
    d = 3
    M = 1 << P
    starts = [1, M//2 + 1, 7*M+5, (1 << (P+75)) + 13]
    blocks = [range(x, x+M) for x in starts]
    items = {x for block in blocks for x in block}
    X = max(items)
    n = P
    schedule = []
    while n > d:
        schedule.append(n)
        n -= min(n-d, (n+stride-1)//stride)
    schedule.append(d)
    live = {n: {} for n in schedule}
    words = {}
    for x in items:
        path = list(walk(x, sum(schedule[:-1])))
        words[x] = path[P][3]
        t = 0
        for n in schedule:
            K = 1 << (P-n)
            z, j, a, _ = path[t]
            assert K*3**j <= 1 << t < 2*K*3**j
            assert t == next(i for i, (_, k, _, _) in enumerate(path)
                             if 1 << i >= K*3**k)
            assert 0 <= a <= (4*n+4)*K*3**j
            live[n][x] = t, z, j
            if n == d:
                break
            b = min(n-d, (n+stride-1)//stride)
            # Prefix bounds serve the asymptotic date count only.
            # Here use just the final multiplier test of each stage.
            if 3**(path[t+n][1]-j) > 1 << (n-b):
                break
            t = next(i for i in range(t+1, t+n+1)
                     if 1 << i >= (K << b)*3**path[i][1])
    for block in blocks:
        assert len({words[x] for x in block}) == M
    for n, current in live.items():
        K = 1 << (P-n)
        W = (4*n+4)*K
        V = (X + W + K - 1)//K
        ranks = {}
        grouped = defaultdict(list)
        output = set()
        for x, (t, z, j) in current.items():
            assert 0 < z <= V
            assert ranks.setdefault(t, j) == j
            grouped[t, z].append(x)
            output.add(z)
        for fiber in grouped.values():
            assert max(fiber) - min(fiber) <= W and len(fiber) <= W+1
        assert len(current) <= (W+1)*len(ranks)*len(output)
        pairs = sum(len(f)**2 for f in grouped.values())
        assert len(current)**2 <= pairs*len(ranks)*len(output)
        for block in blocks:
            by_time = defaultdict(list)
            for x in block:
                if x in current:
                    t, z, _ = current[x]
                    by_time[t].append(z)
            for values in by_time.values():
                assert max(values) - min(values) <= (1 << n) + 4*n + 4
                if (1 << n) > 4*n + 4:
                    sizes = defaultdict(int)
                    for z in set(values):
                        sizes[z % (1 << n)] += 1
                    assert max(sizes.values()) <= 2
    lost = len(items) - len(live[d])
    assert lost and live[d]
    return len(items), sum(map(len, live.values())), lost, len(output)


def high_pairs():
    """Exercise different dates on the two sides, without outcome tests."""
    from fractions import Fraction

    P, d, B = 12, 7, 120
    K, M = 1 << (P-d), 1 << P
    W = (4*d+4)*K

    def stop(x):
        for t, (z, j, a, _) in enumerate(walk(x, B)):
            if (1 << t) < K*3**j:
                continue
            if a > W*3**j:
                return None
            scale = (1 << t)*3**(B-j)
            assert 3**B*x <= scale*z <= 3**B*(x+W)
            assert z > 3**B*(M+W)
            return t, z, Fraction(1 << t, 3**j)
        return None

    fibers = [defaultdict(list), defaultdict(list)]
    take = defaultdict(list)
    for j in range(6):
        center = 3**j*((1 << 300) + 24981)
        for u in range(center - M//6 + 1, center + M//6):
            a, b = stop(u), stop(3*u)
            if a is None or b is None:
                continue
            t, z, q = a
            s, w, r = b
            fibers[0][z].append((u, q))
            fibers[1][w].append((3*u, r))
            slope = 3*q/r
            shift = w - int(slope*z)
            assert 3 < 2*slope < 12
            assert -3*(4*d+4) <= shift <= 4*d+4
            take[u % (W+1)].append((t-s, slope, shift, z, w))

    for table in fibers:
        for group in table.values():
            xs, qs = zip(*group)
            assert len(set(qs)) == 1 and max(xs)-min(xs) <= W
    selected = max(take.values(), key=len)
    assert (W+1)*len(selected) >= sum(map(len, take.values()))
    assert len({p[3] for p in selected}) == len({p[4] for p in selected}) == len(selected)
    slopes = defaultdict(set)
    for delay, slope, shift, z, w in selected:
        slopes[delay].add(slope)
        assert w == int(slope*z)+shift
    assert max(map(len, slopes.values())) <= 2 and any(slopes)
    print("high paired stops, distinct left/right, selected, selected delays")
    print(sum(map(len, take.values())), *map(len, fibers), len(selected), len(slopes))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    constants()
    runs = [example(P, stride) for P in range(6, 13) for stride in (4, 32768)]
    print("runs, summed inputs, crossing checks, discarded, summed final distinct")
    print(len(runs), *map(sum, zip(*runs)))
    high_pairs()
