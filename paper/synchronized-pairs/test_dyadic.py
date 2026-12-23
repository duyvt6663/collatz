"""Independent forward and inverse checks for the dyadic comparison."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from unittest import TestCase

import dyadic as dy
from verify import advance, label


def runs(x, steps):
    gaps = [0]
    for _ in range(steps):
        if x % 2:
            gaps.append(0)
        else:
            gaps[-1] += 1
        x = advance(x)
    return gaps


def first_entry(x):
    odds = 0
    for h in range(1000):
        if x <= 2:
            return x, h, odds
        odds += x % 2
        x = advance(x)
    raise AssertionError("example did not reach the ordinary cycle")


def inverses(z, length, odds):
    if length == 0:
        if odds == 0:
            yield z
        return
    if odds < length:
        yield from inverses(2*z, length-1, odds)
    if odds and z % 3 == 2:
        yield from inverses((2*z-1)//3, length-1, odds-1)


def singleton(gaps):
    if len(gaps) == 1:
        return True  # All-even list in the component convention.
    return gaps[0] < 2 and all(e < 2*3**i for i, e in enumerate(gaps[1:]))


class DyadicTests(TestCase):
    def test_frequency_endpoints(self):
        for q in dy.ROWS:
            previous = 0
            for lost in range(1, 120):
                size = dy.list_cost(q, lost)
                self.assertGreater(size - lost, previous)
                previous = size - lost
                for k in (size-1, size):
                    p = Q(lost, k)
                    passed = p > q if q == dy.STRICT else p >= q
                    self.assertEqual(passed, k < size)
        self.assertEqual(dy.list_cost(dy.STRICT, 17), 50)
        self.assertEqual(dy.list_cost(dy.WEAK, 3), 9)

    def test_failed_cell_deficit(self):
        # Classify actual forward words. Here the old denominator forces a
        # positive deficit even after pooling all four words through Z_1.
        images = {y: runs(y, 19) for y in range(1, 946)
                  if label(y, 19) == (20, 9)}
        four = {y for y, gaps in images.items() if max(gaps[:2]) < 2}
        self.assertEqual(four, {465, 473, 507, 513})
        singles = {y for y in four if y % 3 == 2 and y <= 473 and
                   all(e < 2*3**i for i, e in enumerate(images[y][1:]))}
        self.assertEqual(singles, {473})
        cell = {y for y in images if runs(y, 3) == [0, 1, 0]}
        self.assertEqual(cell, {465, 473, 513})
        self.assertGreater(513, 473*dy.RHO)
        for q in dy.ROWS:
            self.assertLess(Q(1, len(cell)), q)
            for z, deficit in [(945, 0), (int(473*dy.RHO), 1)]:
                b = sum(y <= z and y % 3 != 2 for y in four)
                capacity = max(i for i in range(b+1) if dy.list_cost(q, i)-i <= b)
                self.assertEqual(max(0, len(singles)-capacity), deficit)

    def test_cycle_boundary(self):
        # First entry and a common late clock give different partitions.
        self.assertEqual(label(4, 3), label(5, 3))
        self.assertNotEqual(first_entry(4), first_entry(5))
        forward, backward, groups = {}, {}, defaultdict(set)
        for x in range(1, 4097):
            key, image = first_entry(x), first_entry(advance(x))
            self.assertEqual(forward.setdefault((x % 2, key), image), image)
            self.assertEqual(backward.setdefault((x % 2, image), key), key)
            groups[key].add(x)
        for (entry, h, odds), starts in groups.items():
            if h == 0:
                self.assertEqual(starts, {entry})
            elif h <= 18:
                # 4 is the unique off-cycle predecessor of 2.
                self.assertEqual(entry, 2)
                expected = {x for x in inverses(4, h-1, odds) if x <= 4096}
                self.assertEqual(starts, expected)
        self.assertEqual(groups[2, 4, 0], {32})  # three evens to the parent
        self.assertEqual(groups[2, 0, 0], {2})

    def test_odd_minimum_and_omitted_classes(self):
        # Full inverse lists, including runs ending at the last position.
        # Check the two inequalities at each entry and just before it.
        saw_later = saw_pair = saw_long = False
        for z in range(1, 24):
            for n in range(1, 16):
                for odds in range(1, n+1):
                    rows = {x: runs(x, n) for x in inverses(z, n, odds)}
                    if not rows:
                        continue
                    if len(rows) <= 2 and min(rows) % 2:
                        saw_pair |= len(rows) == 2
                        self.assertFalse(any(x % 4 == 0 for x in rows))
                        self.assertTrue(all(singleton(g) for g in rows.values()))
                    omitted = {x for x, g in rows.items() if max(g[:2]) >= 2}
                    nonsingle = {x for x, g in rows.items()
                                 if x % 3 == 2 and not singleton(g)}
                    saw_later |= bool(nonsingle - omitted)
                    saw_long |= any(x % 1024 == 0 for x in nonsingle)
                    for cutoff in {y-d for y in rows for d in (0, 1)}:
                        r = sum(x <= cutoff for x in nonsingle)
                        multiples = sum(x <= cutoff and x % 4 == 0 for x in rows)
                        extension = sum(x <= cutoff+128 for x in omitted)
                        long = sum(x <= cutoff and x % 1024 == 0 for x in nonsingle)
                        self.assertLessEqual(r, multiples)
                        self.assertLessEqual(2*r, extension+long)
        self.assertTrue(saw_later and saw_pair and saw_long)

    def test_even_minimum_can_fail(self):
        # The only start through 44 is even. The favorable 44 is a
        # nonsingleton despite the complete list having size two.
        pair = sorted(inverses(17, 3, 1))
        self.assertEqual(pair, [44, 45])
        self.assertEqual(44 % 3, 2)
        self.assertLess(45, 44*dy.RHO)
        self.assertFalse(singleton(runs(44, 3)))
        self.assertEqual(sorted(inverses(4, 4, 1)), [20, 21])

    def test_three_members(self):
        # A genuine first-entry label with one even member. Its only
        # favorable image passes since it is isolated at the first parity.
        triple = sorted(inverses(4, 15, 7))
        self.assertEqual(triple, [49, 50, 51])
        self.assertEqual({first_entry(x) for x in triple}, {(2, 16, 7)})
        self.assertEqual([x for x in triple if x % 3 == 2], [50])
        self.assertEqual([x for x in triple if x % 2 == 0], [50])
        self.assertTrue(singleton(runs(50, 15)))
        # At 4096 check the halving assignment on all labels with a unique
        # even member divisible by four, regardless of label size.
        groups = defaultdict(list)
        for x in range(1, 4097):
            groups[first_entry(x)].append(x)
        charged = set()
        for starts in groups.values():
            even = [x for x in starts if x % 2 == 0]
            if len(even) != 1 or even[0] % 4:
                continue
            half = even[0] // 2
            key = first_entry(half)
            self.assertNotIn(key, charged)
            charged.add(key)
            self.assertEqual([x for x in groups[key] if x <= 2048], [half])
            self.assertEqual(half % 2, 0)
        self.assertTrue(charged)

    def test_triple_coefficient(self):
        e, r, lost = 18, 10, 17
        k = e+r+lost
        even = Q('2.34')*(Q('4.75')*e**2 + Q('5.5')*e)
        d = 2*r+dy.list_cost(dy.STRICT, lost)
        base = even+d*d - Q('4.5')*k*k - Q('5.5')*k
        self.assertEqual(base + Q('6.27')*r*r, -Q(2, 25))
        self.assertGreater(base + Q('6.28')*r*r, 0)

    def test_rounded_prefix_averages(self):
        # Visit all short words directly with rational arithmetic and round
        # by the grid spacing, independently of the continuation recurrence.
        means = dy.prefix_means(7)
        for m in range(1, 8):
            count = 0
            for suffix in product((0, 1), repeat=m-1):
                for i in range(dy.BINS):
                    v = 7 - i*dy.PRICE/dy.BINS
                    for bit in (1,) + suffix:
                        v = ((v+1)*(3 + Q(1, dy.FLOOR))/2 if bit else v/2)
                        if v < 7:
                            break
                        spacing = Q(7, dy.WIDTH)
                        while v >= 2*dy.WIDTH*spacing:
                            spacing *= 2
                        v = -(-v // spacing)*spacing
                    else:
                        count += 1
            self.assertEqual(means[m], count*dy.PRICE/(dy.BINS*2**m))
