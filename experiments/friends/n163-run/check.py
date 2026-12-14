"""Run from this directory with assertions enabled, after building parity.cpp."""
from collections import defaultdict
from fractions import Fraction
from subprocess import check_output
from sys import argv

assert __debug__
TABLE = ' '.join(str((3**a).bit_length()-1) for a in range(1025))
TARGETS = (139105294994, 184775702690)
P = Fraction(3**22, 2**34)


def step(x, sign=1):
    return (3*x + sign)//2 if x % 2 else x//2


def search(pair, cap, k, horizon=0):
    data = f'{TABLE}\n{k} {horizon} {cap} {pair[0]} {pair[1]}\n'
    lines = check_output(['./parity'], input=data, text=True).splitlines()
    stats = dict(zip(lines[0].split(), map(int, lines[1].split())))
    hits = sorted(tuple(map(int, line.split())) for line in lines[2:])
    assert stats['hits'] == len(hits)
    return stats, hits


def winners(paths):
    def score(t):
        return Fraction(3**t[3], 2**t[2])
    best = max(map(score, paths))
    return sorted(t for t in paths if score(t) == best)


def small():
    # Include the zero-length path for every target. No seed above max_x can
    # beat or tie it for +1. Do not stop brute force even on repeated states.
    horizon = 64
    xs = list(range(1, 129)) + [242, 364, 911, 1367, 2051, 3077, 4616, 8192]
    wanted = set(xs)
    raw, grown = defaultdict(list), defaultdict(list)
    counts = {k: 0 for k in (1, 7, 13, 16)}
    for y in range(1, max(xs)+1):
        x, p, a, good = y, 1, 0, True
        for n in range(horizon+1):
            if x in wanted:
                entry = (y, x, n, a)
                raw[x].append(entry)
                if good:
                    grown[x].append(entry)
            if n in counts and good:
                counts[n] += 1
            if x % 2:
                a += 1
                p *= 3
            x = step(x)
            good = good and p > 2**(n+1)
    comparisons = 0
    for k, count in counts.items():
        for pair in zip(xs[::2], xs[1::2]):
            stats, hits = search(pair, max(xs), k, horizon)
            assert stats['starts'] == count
            assert hits == sorted(grown[pair[0]] + grown[pair[1]])
            for x in pair:
                assert winners([t for t in hits if t[1] == x]) == winners(raw[x])
                comparisons += 1
    print('plus seeds', max(xs), 'lengths 0..', horizon, 'targets', len(xs),
          'winner comparisons', comparisons, 'gate counts', counts)
    print('plus raw visits', sum(map(len, raw.values())),
          'growing visits', sum(map(len, grown.values())))


def minus():
    # Unpruned inverse traversal gives all seeds and lengths, even for cycles.
    # Compare exact winners to multiplier pruning and two invalid +1 shortcuts.
    horizon = 16
    lost_state, lost_cap = [], []
    for x in range(1, 129):
        paths = []
        layer = [(x, 0)]
        for n in range(horizon+1):
            prev = []
            for y, a in layer:
                paths.append((y, x, n, a))
                prev.append((2*y, a))
                if y % 3 == 1:
                    prev.append(((2*y+1)//3, a+1))
            layer = prev
        best = winners(paths)
        # Direct forward enumeration. A growing winner has y <= x + n/3
        # by dividing out the multiplier after every step.
        kept, state = [], []
        for y in range(1, x+horizon//3+1):
            z, a, above = y, 0, True
            for n in range(horizon+1):
                if n and 3**a <= 2**n:
                    break
                if z == x:
                    kept.append((y, x, n, a))
                    if above:
                        state.append((y, x, n, a))
                a += z % 2
                z = step(z, -1)
                above = above and z > y
        assert winners(kept) == best
        if winners(state) != best:
            lost_state.append(x)
        if any(y*3**a > x*2**n for y, _, n, a in best):
            lost_cap.append(x)
        if x in (1, 4, 5, 17):
            print('minus', x, 'winners (seed,target,n,a)', best)
    print('minus targets 128 lengths 0..16, state-cut failures', lost_state,
          'cap failures at winning score', len(lost_cap))
    assert {1, 5, 17} <= set(lost_state) and 4 in lost_cap


def full():
    bounds = [divmod(x << 34, 3**22) for x in TARGETS]
    print('quotients and remainders', bounds, flush=True)
    stats, hits = search(TARGETS, max(q for q, _ in bounds), 27)
    print(stats)
    print('all growing hits (seed,target,n,a)', hits)
    expected = []
    for x, y in zip(TARGETS, (76154559483, 101157272571)):
        assert 5 < x/P-y < 6
        paths = [t for t in hits if t[1] == x]
        assert winners(paths) == [(s, x, 34, 22) for s in (y, y+4)]
        traces = []
        for s in (y, y+4):
            z, p, trace = s, 1, []
            for n in range(1, 36):
                trace.append(z)
                p *= 3**(z % 2)
                z = step(z)
                assert (p > 2**n) == (n <= 34)
            assert trace[34] == x and z == x//2 and p == 3**22
            traces.append(trace)
            expected.append((s, x, 34, 22))
        assert set(traces[0]) & set(traces[1]) == {x}
        z, seen = x, set()
        while z != 1:
            assert z not in seen and len(seen) < 1000
            seen.add(z)
            z = step(z)
        print(x, 'penultimate states', *(t[33] for t in traces),
              'step 35', x//2, 'to 1', len(seen))
    # The union cap also admits short paths above the smaller target's cap.
    # Compare the same windows as N163, and check every reported visit directly.
    for y, x, n, a in hits:
        z, m = y, 0
        for j in range(1, n+1):
            m += z % 2
            z = step(z)
            assert 3**m > 2**j
        assert z == x and m == a
    qualified = [t for t in hits if Fraction(3**t[3], 2**t[2]) >= P]
    assert qualified == sorted(expected)
    for depth in (23, 27):
        assert [t for t in hits if t[2] > depth] == qualified
    print('hits at or above P', qualified)
    assert stats['classes'] == 1762293 and stats['starts'] == 1328205827


if __name__ == '__main__':
    if argv[1:] == ['full']:
        full()
    else:
        assert not argv[1:]
        small()
        minus()
