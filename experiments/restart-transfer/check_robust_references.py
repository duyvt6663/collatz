"""Finite replay of the reference contrasts. Slope 17/32 is illustrative."""
from collections import defaultdict
from fractions import Fraction


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def lists(r, h):
    units = [u for u in range(1, r + 1) if u % 3]
    groups = defaultdict(lambda: {u: [] for u in units})
    for x in range(1 << r, 2 << r):
        if x % 3 == 0:
            continue
        y, k, prefix = x, 0, 0
        for i in range(1, r + 1):
            bit = y % 2
            k += bit
            if 32 * k <= 17 * i:
                break
            if i <= h:
                prefix = 2 * prefix + bit
            if i == h and 4 * k < 3 * h:
                break
            y = step(y)
        else:
            pool = groups[prefix, x % 3]
            # Up through r departures the state cannot be a unit <= r here.
            assert y > r
            seen = set()
            for _ in range(r, 20 * r + 1):
                if y in pool and y not in seen:
                    pool[y].append(x)
                    seen.add(y)
                if y == 1:
                    break
                y = step(y)
    for pool in groups.values():
        size = min(u * len(pool[u]) for u in units) // 4
        used, selected = set(), {}
        for u in reversed(units):
            need = size // (u * u)
            selected[u] = [x for x in pool[u] if x not in used][:need]
            assert need and len(selected[u]) == need, (r, h, size, u)
            used.update(selected[u])
        yield selected


def path(x, limit):
    seen = set()
    for _ in range(limit + 1):
        seen.add(x)
        if x == 1:
            return seen
        x = step(x)
    raise AssertionError("insufficient finite check horizon")


def check(r, h):
    groups, total = 0, 0
    for selected in lists(r, h):
        groups += 1
        means, branches = {}, {}
        for u, xs in selected.items():
            paths = [path(x, 21 * r + 200) for x in xs]
            assert all(u in p for p in paths)
            total += len(xs)
            means[u] = Fraction(sum(5 in p for p in paths), len(paths))
            if u in (5, 16):
                branches[u] = set.union(*paths) - {1, 2}
        # For every single absorbing input >2, both lists can be affected
        # only for the two exceptional inputs.
        assert branches[5] & branches[16] == {4, 8}
        scores = {b: sum((m - means[b]) / (u * u)
                         for u, m in means.items()) for b in (5, 16)}
        assert scores[16] >= Fraction(1, 25)
        assert scores[5] <= -Fraction(1, 256)
    assert groups
    print(f"r={r}, h={h}, groups={groups}, selected sites={total}")


if __name__ == "__main__":
    check(20, 6)
