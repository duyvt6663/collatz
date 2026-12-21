"""Three independent calendars for LongerAges. No large-depth inference."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name('check_aged_loss.py')))
H, words, step = base['H'], base['words'], base['step']
binary = run_path(str(Path(__file__).with_name('check_phase_code.py')))
inverse = binary['inverse']


@lru_cache(maxsize=None)
def partners(j, t):
    sites = set()
    for y in range(1, (1 << (j//2))+1):
        z = y
        for _ in range(t+1):
            sites.add(z)
            z = step(z)
    return sites


def clear(x, path, j, t):
    bound = 1 << (j//2)
    if bound < x:
        return not partners(j, t).intersection(path[:t+1])
    for y in range(1, x):
        for _ in range(t+1):
            if y in path[:t+1]:
                return False
            y = step(y)
    return True


def direct(j, upper, stats):
    # No tests on the parities other than the row's defining conditions.
    present = {}
    regular = {}
    for x in range(3, 2 << H(j, upper), 2):
        path = [x]
        times = []
        while len(times) <= j:
            v = step(path[-1])
            path.append(v)
            if v % 2:
                times.append(len(path)-1)
                ok = times[-1] <= H(len(times), True) if upper else v >= x
                if not ok and len(times) <= j:
                    break
        if len(times) <= j or x >= 2 << times[j-1]:
            continue
        b = x.bit_length()-1
        age = j-sum(v % 2 for v in path[:b])
        present[x] = (tuple(times[:j]), age, not ok)
        if not upper:
            t = times[j-1]
            test = clear(x, path, j, t)
            skip = 3**t*((1 << (j//2))+1) <= x << t
            if skip:
                assert test
                stats['size exclusions'] += 1
            if test:
                gone = not ok or not clear(x, path, j+1, times[j])
                regular[x] = (tuple(times[:j]), age, gone)
                if gone and ok:
                    stats['additional meeting losses'] += 1
            else:
                stats['blocked by growing list'] += 1
    return present, regular


def restricted(j, w):
    x = inverse(w)
    if x <= 1:
        return False
    if x >= 2 << max(i for i, v in enumerate(w) if v):
        return False
    # Independently compare each partner with the inverted path.
    t = max(i for i, v in enumerate(w) if v)
    p = [x]
    for _ in range(t):
        p.append(step(p[-1]))
    if min(p) < x:
        return False
    site = set(p)
    for y in range(1, min(x, (1 << (j//2))+1)):
        u = y
        for _ in range(t+1):
            if u in site:
                return False
            u = (3*u+1)//2 if u % 2 else u//2
    return True


def comparison(j, upper, stats):
    present, grown = {}, {}
    for times in words(j, upper):
        t = times[-1]
        mask = set((0,)+times)
        w = tuple(int(i in mask) for i in range(t+1))
        z = w+(0,)*(H(j+1, upper)-t)
        for path in (w, z):
            n = len(path)
            assert path[0] == path[t] == 1 and sum(path[:t]) == j and sum(path) == j+1
            assert all(sum(path[:min(n, H(i, upper)+1)]) >= i+1 for i in range(1, j+1))
            for r in range(1, j+1):
                assert sum(sum(path[:b]) == r for b in range(1, t+1)) == (
                    times[r-1] - (times[r-2] if r > 1 else 0))
            stats['binary masks'] += 1
        x = inverse(w)
        assert x not in present
        if x == 1:
            continue
        age = j-sum(w[:x.bit_length()-1])
        loss = x == inverse(z)
        present[x] = (times, age, loss)
        if upper or not restricted(j, w):
            continue
        if not loss:
            v = x
            for _ in range(t):
                v = step(v)
            gap = ((3*v+1) & -(3*v+1)).bit_length()-1
            nxt = w+(0,)*(gap-1)+(1,)
            assert inverse(nxt) == x
            loss = not restricted(j+1, nxt)
        grown[x] = (times, age, loss)
    return present, grown


if __name__ == '__main__':
    stats = Counter()
    for upper in (False, True):
        previous = None
        for j in range(3, 11):
            actual, growing = direct(j, upper, stats)
            counted, added = comparison(j, upper, stats)
            assert actual == counted and growing == added
            stats['entries'] += len(actual)
            stats['losses'] += sum(t[-1] for t in actual.values())
            stats['growing entries'] += len(growing)
            if previous is not None:
                for before, now in zip(previous, (actual, growing)):
                    for x, (times, age, lost) in before.items():
                        assert lost == (x not in now)
                        if not lost:
                            assert now[x][0][:-1] == times and now[x][1] == age+1
                            stats['age increments'] += 1
            previous = actual, growing
    assert stats['size exclusions'] and stats['additional meeting losses']
    print(dict(stats))
