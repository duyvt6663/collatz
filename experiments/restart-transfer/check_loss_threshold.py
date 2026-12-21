"""Rational replay of the tail filters. Finite lists are drained at their last date."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
from random import Random
from runpy import run_path

base = run_path(str(Path(__file__).with_name('check_first_loss.py')))
ceiling, step = base['ceiling'], base['step']


def tables(N):
    p = [F(1)]
    row = [1]
    for i in range(1, 5*N+1):
        m = ceiling(i)
        prefix = [0]
        for j in range(m):
            prefix.append(prefix[-1]+(row[j] if j < len(row) else 0))
        row = prefix
        p.append(F(sum(a << (m-j) for j, a in enumerate(row)), 1 << m))
    z = F(3, 2)**8/32
    q = {r: sum(p[r:5*r])+F(15, 2)*z**r/(1-z) for r in range(1, N+1)}
    for i in range(1, 5*N+1):
        assert p[i]**5 <= F(3, 2)**5*z**i
    for r in range(1, N):
        assert q[r] >= p[r]+q[r+1]
    assert q[N] >= p[N]
    return p, q


def actual(N):
    # All starts relevant to the first N rows, including smaller meeting partners.
    first = {}
    rows = [defaultdict(F) for _ in range(N+2)]
    pairs = [defaultdict(F) for _ in range(N+2)]
    for x in range(1, 2 << ceiling(N)):
        path = [x]
        for _ in range(2*N):
            path.append(step(path[-1]))
        if x > 1 and x % 2:
            used = x.bit_length()-1
            r = sum(v % 2 for v in path[:used])
            hit = min((max(i, first[v]) for i, v in enumerate(path) if v in first),
                      default=2*N+1)
            j = 0
            for i, v in enumerate(path[1:], 1):
                if v < x:
                    break
                if v % 2 == 0:
                    continue
                j += 1
                assert i <= 2*j
                if j > N:
                    break
                if x >= 2 << i:
                    assert j < r
                    continue
                assert r <= j
                rows[j][r] += F(1, x)
                if i < hit:
                    pairs[j][r] += F(1, x)
        for i, v in enumerate(path):
            if i < first.get(v, 2*N+1):
                first[v] = i
    return rows, pairs


def check(rows, p, q, c, stats):
    N = len(rows)-2
    total = [sum(r.values(), F(0)) for r in rows]
    D = [F(0)]
    kept = [F(0)]
    for j in range(1, N+1):
        a = total[j]
        assert rows[j][j] <= p[j]
        losses = {r: rows[j][r]-rows[j+1][r] for r in range(1, j+1)}
        assert all(w >= 0 for w in losses.values())
        D.append(sum(losses.values(), F(0)))
        kept.append(sum((w for r, w in losses.items() if q[r] > c*a), F(0)))
        assert total[j+1] == a-D[j]+rows[j+1].get(j+1, 0)
        H = G = F(0)
        for r in range(1, j+1):
            H += rows[j][r]
            G += losses[r]
            if q[r+1] <= c*H:
                break
        assert H <= a <= (1+c)*H
        assert kept[j] <= G <= D[j]
        stats['filter rows'] += 1
        stats['reduced prefixes'] += (r < j)
        stats['some losses omitted'] += (kept[j] < D[j])
    for j in range(1, N+1):
        if total[j] and total[j] == max(total[j:]):
            assert sum(kept[j:]) >= (1-c)*total[j]
            assert sum(D[j:])-sum(kept[j:]) <= c*total[j]
            stats['tail maxima'] += 1

    # Use size-index analogue of the second rule. The same finite implication
    # works for any q with total later admissions at most q/2.
    for r in (3, 12, 29, 40, 53, 60, 68, 80):
        if r > N:
            continue
        level = 2*q[r]
        n = max((j for j in range(1, N+1) if total[j] >= level), default=None)
        if n is None:
            continue
        assert sum(rows[i][i] for i in range(r, N+1)) <= level/2
        old = sum(rows[j][i]-rows[j+1][i] for j in range(n, N+1)
                  for i in range(1, min(j+1, r)) if total[j+1] < level)
        assert old >= total[n]-level/2 and max(total[n:]) == total[n]
        stats['last crossings'] += 1


def exercise(p, q, stats):
    rng = Random(1973)
    for j in range(12):
        # Later cohorts can rise after earlier ones vanish. Include ties,
        # coordinated drops, and isolated entries with very small weights.
        N = 88
        rows = [defaultdict(F) for _ in range(N+2)]
        for r in range(1, N+1):
            for t in range(3):
                if rng.randrange(5) == 0:
                    continue
                cost = p[r]/(4 << rng.randrange(9))
                end = r+rng.randrange(7) if t else r+rng.randrange(47)
                if j % 3 == 0:
                    end = r+30-r % 31
                for i in range(r, min(N, end)+1):
                    rows[i][r] += cost
        for c in (F(1, 2), F(19, 20)):
            check(rows, p, q, c, stats)


if __name__ == '__main__':
    p, q = tables(120)
    stats = Counter()
    for rows in actual(10):
        check(rows, p, q, F(1, 2), stats)
    exercise(p, q, stats)
    assert stats['some losses omitted'] and stats['last crossings']
    print('Q at 16, 32, 64 and 120', *(float(q[i]) for i in (16, 32, 64, 120)))
    print(dict(stats))
