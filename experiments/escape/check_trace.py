"""Exact forward replay for Trace.lean, with an independent small all-pairs check.

Run with Python 3.9+ and assertions enabled. A date beyond the chosen cap is
always reported as unresolved. No external package or stored orbit is used.
"""

from argparse import ArgumentParser


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def trace(x, cap, dates):
    """Return first failure (or cap+1) and steps. dates stores positive visit times."""
    infinity = cap + 1
    best = dates.pop(x, infinity)
    # At this point every state <= x implicitly has earliest visit time zero.
    z = x
    for i in range(1, cap + 1):
        z = step(z)
        if z <= x:
            return min(i, best), i
        d = dates.get(z, infinity)
        if d <= i:
            return min(i, best), i
        # This collision may matter, but our earlier arrival can improve later dates.
        if d < best:
            best = d
        dates[z] = i
    return best, cap


def descent_or_repeat(x, cap):
    """Independent ordinary test. A repeat anywhere, including above x, counts."""
    seen = {x}
    z = x
    for i in range(1, cap + 1):
        z = step(z)
        if z < x or z in seen:
            return i
        seen.add(z)
    return cap + 1


def naive_check(B=64, cap=40):
    """Directly enumerate x, y, i, j in the definition of clear."""
    paths = []
    for x in range(1, B + 1):
        row = [x]
        for _ in range(cap):
            z = row[-1]
            row.append(z // 2 if z % 2 == 0 else (3 * z + 1) // 2)
        paths.append(row)
    expected = []
    for x, a in enumerate(paths, 1):
        d = e = cap + 1
        for y, b in enumerate(paths[:x], 1):
            for i, z in enumerate(a):
                for j, w in enumerate(b):
                    if z == w and (x != y or i != j):
                        d = min(d, max(i, j))
                        if y == x:
                            e = min(e, max(i, j))
                if z < x:
                    e = min(e, i)
        expected.append((d, e))
    assert expected[0] == (2, 2)
    for h in range(cap + 1):
        dates = {}
        direct = {}
        for x, (d, e) in enumerate(expected, 1):
            actual, steps = trace(x, h, dates)
            assert 0 <= steps <= h
            assert actual == min(h + 1, d)
            assert descent_or_repeat(x, h) == min(h + 1, e)
            # Compare the whole table after each start, including censored runs.
            for i, z in enumerate(paths[x - 1][: h + 1]):
                direct[z] = min(i, direct.get(z, h + 1))
            assert dates == {z: i for z, i in direct.items() if z > x}
    print(f"All pairs verified through x={B}, dates 0..{cap}, all {cap + 1} caps.")


def witness_checks():
    # (x, i, y, j, meeting value, first ordinary descent or repeat)
    examples = [
        (10087, 72, 8415, 2, 18935, 105),
        (381727, 9, 362343, 1, 543515, 173),
        (1126015, 67, 1042431, 13, 67625867, 224),
    ]
    for x, i, y, j, z, e in examples:
        a, b = x, y
        for _ in range(i):
            a = step(a)
        for _ in range(j):
            b = step(b)
        assert y < x and j <= i and a == b == z
        assert descent_or_repeat(x, e) == e
    return {x: i for x, i, y, j, z, e in examples}


def replay(powers, cap):
    dates = {}
    cutoffs = {1 << k for k in powers}
    examples = witness_checks()
    checked = []
    first_gap = best_gap = None
    longest = ordinary = untrace = undesc = earlier = 0
    work = ordinary_work = 0
    last_x = last_u = None
    print("B Dmax first_x Emax first_x D<E steps_D steps_E unresolved_D unresolved_E")
    for x in range(1, max(cutoffs) + 1):
        d, steps = trace(x, cap, dates)
        e = descent_or_repeat(x, cap)
        assert d <= e
        if x in examples:
            assert d == min(cap + 1, examples[x])
            if d <= cap:
                checked.append(x)
        work += steps
        ordinary_work += min(e, cap)
        earlier += d < e
        if d > cap:
            untrace += 1
        elif d > longest:
            longest, last_x = d, x
        if e > cap:
            undesc += 1
        elif e > ordinary:
            ordinary, last_u = e, x
        if not undesc and ordinary > longest:
            if first_gap is None:
                first_gap = (x, longest, ordinary)
            if best_gap is None or ordinary - longest > best_gap[2] - best_gap[1]:
                best_gap = (x, longest, ordinary)
        if x in cutoffs:
            dm, dx = (f">{cap}", "-") if untrace else (longest, last_x)
            em, ex = (f">{cap}", "-") if undesc else (ordinary, last_u)
            print(x, dm, dx, em, ex, earlier, work, ordinary_work, untrace, undesc)

    if first_gap is not None:
        print("First strict gain (B, Dmax, Emax)", first_gap)
        print("Largest gain among resolved prefixes, first cutoff", best_gap)
    print("Checked meeting examples with exact first failure:", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the independent checks are enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--powers", nargs="+", type=int, default=[8, 12, 14, 16, 20])
    parser.add_argument("--cap", type=int, default=1024)
    args = parser.parse_args()
    if args.cap < 0 or min(args.powers) < 0:
        parser.error("Use nonnegative powers and cap.")
    naive_check()
    replay(args.powers, args.cap)
