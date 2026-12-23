"""Exact checks for FirstLoss.md. No input about eventual convergence is used."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

code = run_path(str(Path(__file__).with_name('strict_score.py')))
step = code['step']
decode = code['decode']


def ceiling(j):
    a, b = 3**j, 1 << j
    return ((a*(b+1))//b-1).bit_length()-1


def tail():
    N = 1200
    row = [1]
    total = F(0)
    at = {}
    for n in range(1, N+1):
        lim = ceiling(n)
        # Only needed to reproduce the finite table, not for the argument.
        assert lim == (3**n).bit_length()-1
        current = [0]*(lim+1)
        k = 0
        for i in range(1, lim+1):
            if i-1 < len(row):
                k += row[i-1]
            current[i] = k
        row = current
        total += F(sum(r << (lim-j) for j, r in enumerate(row)), 1 << lim)
        at[n] = total
    q = F(3, 2)**8/32
    assert q < 1
    rem = F(15, 2)*q**(N//5)/(1-q)
    bounds = {}
    for i, digits, num in ((10, 9, 547583493), (64, 9, 6050464), (128, 9, 80852),
                           (256, 12, 29266), (512, 18, 8760)):
        assert num-1 < (total-at[i])*10**digits
        assert (total-at[i]+rem)*10**digits < num
        bounds[i] = F(num, 10**digits)
    return {i: float(b) for i, b in bounds.items()}


def no_drop(x, j):
    v = x
    t = 0
    for _ in range(j):
        w = 3*v+1
        a = (w & -w).bit_length()-1
        t += a
        v = w >> a
        if v < x:
            return False
    return True


def fresh(n):
    # One lifted start per allowed binary prefix, including the
    # possibility that the last gap is still incomplete.
    potential = F(0)
    passing = set()

    def visit(word, j):
        nonlocal potential
        if j < n:
            for a in range(1, ceiling(j+1)-len(word)+1):
                visit(word+(1,)+(0,)*(a-1), j+1)
            return
        x = decode(word)
        assert 1 << len(word) <= x < 2 << len(word)
        assert x not in passing
        potential += F(1, 1 << len(word))
        if no_drop(x, n):
            passing.add(x)

    visit((), 0)
    return passing, potential


def sibling(u, v):
    return ((u % 2 == 1 and v == 3*u+1)
            or (v % 2 == 1 and u == 3*v+1))


def rows():
    # Brute force in increasing start order. The table holds, for each
    # visited integer, its earliest date from any strictly smaller start.
    N = 10
    cap = 2*ceiling(N)+4
    first = {}
    alive = [set() for _ in range(N+1)]
    clear = [set() for _ in range(N+1)]
    losses = [set() for _ in range(N)]
    births = [set() for _ in range(N+1)]
    witness = Counter()
    gates = 0
    for x in range(1, 2 << ceiling(N)):
        path = [x]
        for _ in range(cap):
            path.append(step(path[-1]))
        if x > 1 and x % 2:
            hit = cap+1
            kind = None
            for i, u in enumerate(path):
                if u not in first:
                    continue
                j, v, old = first[u]
                if max(i, j) >= hit:
                    continue
                hit = max(i, j)
                assert old < x
                if j == 0:
                    assert u == old
                    kind = 'drop'
                elif i == 0:
                    assert u == x
                    kind = 'entry'
                else:
                    # At the earliest maximum date, equal predecessors are
                    # impossible. The replacement below verifies this too.
                    if path[i-1] != v:
                        assert sibling(path[i-1], v)
                        kind = 'join'
                    else:
                        raise AssertionError('Earlier meeting omitted')
            if kind:
                witness[kind] += 1
            b = x.bit_length()-1
            selection = sum(u % 2 for u in path[:b])
            gap = 0
            for t in range(1, cap+1):
                u = path[t]
                if not u % 2:
                    continue
                gap += 1
                if u < x or gap > N:
                    break
                assert selection <= gap if x < 2 << t else selection > gap
                if selection > gap:
                    continue
                alive[gap].add(x)
                if t < hit:
                    clear[gap].add(x)
                if selection == gap:
                    births[gap].add(x)
                    assert t <= ceiling(gap)
                if gap < N:
                    gates += 1
                    w = 3*u+1
                    bound = (w//x).bit_length()-1
                    if w % (2 << bound) == 0:
                        losses[gap].add(x)
                    assert (x in losses[gap]) == (w//(w & -w) < x)
            else:
                raise AssertionError('Cutoff too short')
        for j, u in enumerate(path):
            if u not in first or j < first[u][0]:
                first[u] = (j, path[j-1] if j else None, x)
    for j in range(1, N+1):
        new, price = fresh(j)
        assert new == births[j] == alive[j]-alive[j-1]
        assert alive[j-1]-alive[j] == losses[j-1]
        assert clear[j] <= alive[j]
        assert clear[j]-clear[j-1] <= new
        assert sum(F(1, x) for x in new) <= price
    assert set(witness) == {'drop', 'entry', 'join'}
    return gates, len(alive[N]), len(clear[N]), dict(witness)


if __name__ == '__main__':
    print("New entry upper bounds", tail())
    print("Drop gates, alive and clear at 10, first meeting types", rows())
