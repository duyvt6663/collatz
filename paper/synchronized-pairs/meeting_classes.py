"""Count first meetings with a positive gap divisible by three, without a cutoff.

A class fixes both words. It gives a progression of pairs, so two classes
can share the same smaller member. The recurrence is in Appendix C.
"""

from collections import Counter
from functools import lru_cache
from math import comb


def stationary(state):
    a, b, carry = state
    return carry == (1 << a) - (1 << b)


def advances(state):
    """One more odd position in reverse order. Leave out self-loops."""
    a, b, carry = state
    for u in range(a + 1):
        for v in range(b + 1):
            c, remainder = divmod(2*carry + (1 << u) - (1 << v), 3)
            if not remainder and (u, v, c) != state:
                yield u, v, c


def first_states(evens):
    if evens < 0:
        raise ValueError("negative number of even inputs")
    for u, v, carry in advances((evens, evens, 0)):
        if (u == evens) != (v == evens):
            yield u, v, carry


def next_stops(difference):
    """Lengths to the next distinct stationary state from minimum four."""
    if difference < 1:
        raise ValueError("the first count must be larger")
    a = 4 + difference
    start = (a, 4, (1 << a) - 16)
    paths = Counter()

    def visit(state, length):
        if length and stationary(state):
            paths[state, length] += 1
            return
        for successor in advances(state):
            visit(successor, length + 1)

    visit(start, 0)
    return paths


@lru_cache(None)
def compressed(evens):
    """Count paths without waiting, indexed by (gap/3, length, loop sites)."""
    @lru_cache(None)
    def suffixes(state):
        a, b, carry = state
        sites = int(stationary(state))
        paths = Counter()
        if carry > 0 and carry % 3 == 0:
            paths[carry//3, 1, sites] += 1
        for successor in advances(state):
            for (d, length, waits), count in suffixes(successor).items():
                paths[d, length + 1, sites + waits] += count
        return paths

    counts = Counter()
    for state in first_states(evens):
        counts.update(suffixes(state))
    suffixes.cache_clear()
    return dict(counts)


def classes(odds, evens):
    """Number of progressions of pairs for each positive gap 3*d, keyed by d."""
    if odds < 0:
        raise ValueError("negative number of odd inputs")
    counts = Counter()
    for (d, length, sites), count in compressed(evens).items():
        if length > odds:
            continue
        if sites:
            counts[d] += count * comb(odds - length + sites - 1, sites - 1)
        elif length == odds:
            counts[d] += count
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    for k in (1, 2):
        print("stationary paths", k, sorted(next_stops(k).items()))
    for e in (4, 5, 6):
        print("10 odd inputs,", e, "even inputs", classes(10, e))
    for h in (1, 2):
        top = Counter()
        for (d, length, sites), count in compressed(4*h + 2).items():
            if sites == h + 1:
                top[d, length] += count
        print("maximal visits", h + 1, sorted(top.items()))
