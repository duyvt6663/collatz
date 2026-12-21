"""Checks for LandingTable.md. No stopping-time label is queried in sampling."""
from collections import defaultdict
from itertools import product


def step(x):
    return x // 2 if x % 2 == 0 else (3*x + 1) // 2


def landing(x, floor, deadline):
    for t in range(deadline + 1):
        if x <= floor:
            assert 2*x > floor and x % 3 != 0
            return x, t
        x = step(x)
    return None


def make_table(H, floor, deadline, residue, modulus):
    rows = defaultdict(list)
    missed = 0
    total = 0
    for x in range(H//2 + 1, H-1):
        if x % modulus != residue:
            continue
        total += 1
        a, b = (landing(z, floor, deadline) for z in (x, x+2))
        if a is None or b is None:
            missed += 1
            continue
        v, i = a
        w, j = b
        if v != w:
            rows[v, w].append((x, i, j))
    return rows, total, missed


def scale(rows, batch):
    return {e: row[:len(row)//batch] for e, row in rows.items()}


def verify():
    assert __debug__
    checks = 0
    for residue, modulus in ((2, 3), (128, 384)):
        table, total, missed = make_table(2**16, 32, 192, residue, modulus)
        assert 0 < sum(map(len, table.values())) <= total - missed
        labels = sorted({z for e in table for z in e})
        assert len(labels) <= 12
        for d in (1, 3, 17, 67):
            sample = scale(table, d)
            count = sum(map(len, sample.values()))
            assert d*count <= total
            for e, targets in sample.items():
                for x, i, j in targets:
                    a, b = x, x+2
                    for _ in range(i):
                        a = step(a)
                    for _ in range(j):
                        b = step(b)
                    assert (a, b) == e
            # Check every binary labeling of this finite landing set.
            for bits in product((0, 1), repeat=len(labels)):
                colors = dict(zip(labels, bits))
                cut = [e for e in table if colors[e[0]] != colors[e[1]]]
                mass = sum(len(table[e]) for e in cut)
                kept = sum(len(sample[e]) for e in cut)
                assert d*kept <= mass <= d*kept + (d-1)*len(cut)
                checks += 1
        print('modulus', modulus, 'pairs', total, 'ordered rows', len(table),
              'outside deadline', missed)
    print('cut and batch checks', checks)


if __name__ == '__main__':
    verify()
