"""Compare the class counts in Appendix C with ordinary positive trajectories."""

from collections import Counter, defaultdict
from unittest import TestCase

import meeting_classes as mc


def labels(x, length):
    odds = 0
    path = [(x, odds)]
    for _ in range(length):
        if x % 2:
            x = 3*x + 1
            odds += 1
        x //= 2
        path.append((x, odds))
    return path


def direct(length):
    """Allow the larger input beyond the end of the smaller input's period."""
    period = 1 << length
    rows = defaultdict(list)
    for x in range(1, 2*period + 1):
        path = labels(x, length)
        rows[path[-1], x % 3].append((x, path))
    counts = defaultdict(Counter)
    for ((_, odds), _), group in rows.items():
        for i, (x, left) in enumerate(group):
            if x > period:
                break
            for y, right in group[i+1:]:
                if all(a != b for a, b in zip(left[:-1], right[:-1])):
                    counts[odds][(y-x)//3] += 1
    return counts


class MeetingClassesTests(TestCase):
    def test_two_full_periods(self):
        for length in range(1, 13):
            actual = direct(length)
            for odds in range(length+1):
                self.assertEqual(mc.classes(odds, length-odds), actual[odds],
                                 (length, odds))

    def test_stationary_table(self):
        a, b = (0, 1, -1), (0, 2, -3)
        self.assertEqual(mc.next_stops(1),
                         {(a, 3): 1, (a, 4): 1, (b, 4): 1, (b, 5): 1})
        self.assertEqual(mc.next_stops(2), {(a, 7): 2, (b, 8): 2})
        for start, ends in [((1, 0, 1), []), ((2, 0, 3), [(0, 0, 2)]),
                            ((0, 1, -1), []), ((0, 2, -3), [(0, 0, -2)]),
                            ((0, 0, 2), []), ((0, 0, -2), [])]:
            self.assertEqual(list(mc.advances(start)), ends)

    def test_maximal_paths(self):
        expected = [{(1, 6): 1, (1, 7): 1},
                    {(1, 9): 1, (1, 10): 2, (1, 11): 1, (1, 14): 2, (1, 15): 2}]
        for h, top in enumerate(expected, 1):
            paths = mc.compressed(4*h + 2)
            self.assertEqual(max(m for d, length, m in paths), h + 1)
            self.assertEqual({(d, length): n for (d, length, m), n in paths.items()
                              if m == h+1}, top)

    def test_four_even_inputs(self):
        for e in range(4):
            self.assertFalse(mc.compressed(e))
        self.assertEqual(mc.compressed(4), {(1, 2, 0): 1, (1, 3, 1): 1})
        for j in range(2, 21):
            for m in (1 if j % 2 == 0 else 3, 5 if j % 2 == 0 else 7):
                x = (m << (j+2)) - 6
                a, b = labels(x, j+4), labels(x+3, j+4)
                self.assertEqual(a[-1], b[-1])
                self.assertEqual(a[-1], ((3**j*m - 1)//4, j))
                self.assertTrue(all(u != v for u, v in zip(a[:-1], b[:-1])))
                self.assertEqual(''.join(str(v%2) for v, _ in a[:-1]),
                                 '0100' + '1'*(j-2) + '01')
                self.assertEqual(''.join(str(v%2) for v, _ in b[:-1]),
                                 '100' + '1'*(j-1) + '00')
        self.assertEqual(labels(74, 6)[-1], (11, 2))
        self.assertEqual(labels(77, 6)[-1], (11, 2))

    def test_repeated_smaller_input(self):
        for x in (80, 592):
            left = labels(x, 9)
            self.assertEqual(left[-1], (2 if x == 80 else 11, 2))
            for gap in (24, 33):
                right = labels(x + gap, 9)
                self.assertEqual(left[-1], right[-1])
                self.assertTrue(all(u != v for u, v in zip(left[:-1], right[:-1])))
