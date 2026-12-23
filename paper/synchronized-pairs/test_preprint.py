"""Cross-check the preprint by direct words, actual pairs and inverse trees."""
import unittest
from collections import defaultdict
from fractions import Fraction
from itertools import product

import certify as c


def forward(x, t):
    word = ''
    for _ in range(t):
        if x & 1:
            word += 'O'
            x += (x+1)//2
        else:
            word += 'E'
            x >>= 1
    return x, word


def inverse_rows(z, n, b, x):
    """Undo n steps, keeping both admissible final odd counts."""
    tree = {(z, 0)}
    for remaining in reversed(range(n)):
        parents = set()
        for v, k in tree:
            if k+remaining >= b-1:
                parents.add((2*v, k))
            if v % 3 == 2 and k < b and k+1+remaining >= b-1:
                parents.add(((2*v-1)//3, k+1))
        tree = parents
    return (sorted(v for v, k in tree if k == b-1 and 2*v <= 3*x+1),
            sorted(v for v, k in tree if k == b and 2*v <= x))


def word_stats(row, t):
    depth = max(t, max(row, default=0).bit_length())
    words = {v: forward(v, depth)[1] for v in row}
    shares = {}
    singletons = set()
    for v, word in words.items():
        gaps = [len(s) for s in word[:t-1].split('O')]
        if v % 3 != 2 or len(gaps) < 3:
            continue
        if all(e < 2*3**max(i-1, 0) for i, e in enumerate(gaps)):
            singletons.add(v)
        first = word.index('O', word.index('O')+1)+1
        frequencies = []
        for length in range(first, depth+1):
            cell = [w for w in row if words[w].startswith(word[:length])]
            frequencies.append(Fraction(sum(w % 3 == 2 for w in cell), len(cell)))
        shares[v] = min(frequencies)
    return shares, singletons


class PreprintTests(unittest.TestCase):
    def test_thresholds_and_integer_rounding(self):
        for l in range(1, 500):
            for q in (c.P, c.Q34):
                k = c.lost(q, l)
                if q == c.P:
                    self.assertLess(Fraction(l, k), q)
                    self.assertGreaterEqual(Fraction(l, k-1), q)
                else:
                    self.assertLessEqual(Fraction(l, k), q)
                    self.assertGreater(Fraction(l, k-1), q)
        self.assertEqual((c.lost(c.P, 0), c.lost(c.Q34, 0)), (0, 0))
        self.assertEqual((c.lost(c.P, 3), c.lost(c.Q34, 17)), (9, 50))

    def test_integer_inequality_including_tail(self):
        for q, params in c.COSTS.items():
            A, B, a, b, d, w, limit = params
            # Enumerate in a cube with independent coordinates instead of
            # partitioning the total. Include the first five tail values.
            for e, r, l, j in product(range(limit+6), repeat=4):
                k = e+r+l+j
                if k > limit+5:
                    continue
                off = (8*l//3+bool(l)) if q == c.P else -(-50*l//17)
                value = a*e**2+b*r**2+d*(2*r+j+off)**2+w*j**2
                self.assertGreaterEqual(value, A*k**2+B*k, (q, e, r, l, j))

    def test_forward_lists_and_ordered_pairs(self):
        trials = 0
        for t, x in product([10, 11, 14, 17, 19, 23, 29, 37, 42],
                            [15, 31, 47, 67, 82, 93, 116, 178, 245]):
            labels = defaultdict(list)
            for v in range(1, x+1):
                z, word = forward(v, t)
                if z > 2:
                    labels[z, word.count('O')].append(v)
            if not labels:
                continue
            for q in [c.P, c.Q34]:
                for h in [3, 5, 8]:
                    case = c.sample(t, x, q, h)
                    trials += 1
                    pairs = inner = arrivals = m = s = support = 0
                    self.assertEqual({r['label'] for r in case['labels']}, set(labels))
                    for record in case['labels']:
                        z, b = record['label']
                        parents = labels[z, b]
                        row, even = inverse_rows(z, t-1, b, x)
                        high = list(row)
                        # The expanded interval is imposed only on the images.
                        upper = (3*x+1)//2+2**(h-3)
                        for v in range((3*x+1)//2+1, upper+1):
                            end, word = forward(v, t-1)
                            if (end, word.count('O')) == (z, b-1):
                                high.append(v)
                        self.assertEqual(record['list'], row)
                        self.assertEqual([v//2 for v in parents if not v % 2], even)
                        frequencies, singles = word_stats(row, t)
                        self.assertEqual(record['shares'], sorted(frequencies.items()))
                        good = [v for v in row if v in singles and
                                (frequencies[v] >= q if q == c.P else frequencies[v] > q)]
                        self.assertEqual(record['passing'], good)
                        passed = {(2*v-1)//3 for v in good}
                        for i, j in product(parents, repeat=2):
                            pairs += 1
                            m += j in passed
                            s += i in passed and j in passed
                            support += bool(passed)
                        for i, j in product(high, repeat=2):
                            if max(i, j) <= x:
                                inner += 1
                            elif forward(z, 1)[0] <= 2:
                                arrivals += 1
                    self.assertEqual(case['C'], pairs)
                    self.assertEqual([case['totals'][k] for k in
                                      ('m', 's', 'support', 'inner', 'arrivals')],
                                     [m, s, support, inner, arrivals])
        self.assertEqual(trials, 444)

    def test_arrival_term_is_needed_for_the_two_height_lemma(self):
        case = c.sample(17, 67, c.P, 3)
        totals = case['totals']
        without = totals['Cplus']-case['C']+totals['inner']
        self.assertEqual((totals['d'], without, totals['arrivals']), (62, 44, 25))
        self.assertGreater(totals['d'], without)
        self.assertLessEqual(totals['d'], without+totals['arrivals'])

    def test_adjacent_pairs_over_full_and_partial_periods(self):
        for t in (10, 11, 12):
            period = 2**t
            labels = [None]
            for x in range(1, 2*period+3):
                z, word = forward(x, t)
                labels.append((z, word.count('O')))
            bad = [a != b for a, b in zip(labels[1:], labels[2:])]
            self.assertEqual(bad[:period], bad[period:2*period])
            failures = sum(bad[:period])
            n = pairs = mismatches = 0
            sizes = defaultdict(int)
            for x, key in enumerate(labels[1:], 1):
                if x > 1 and labels[x-1][0] > 2 and labels[x-1] != key:
                    mismatches += 1
                last = int(key[0] > 2)
                if last:
                    n += 1
                    pairs += 2*sizes[key]+1
                    sizes[key] += 1
                k, r = divmod(x-1, period)
                self.assertGreaterEqual(2*mismatches, 3*n-pairs-2*last)
                self.assertLessEqual(mismatches, k*failures+min(r, failures))

    def test_inverse_trees_after_appending_odd_steps(self):
        for t0, x0, z, b, D, E, good in c.EXAMPLES:
            self.assertEqual(inverse_rows(z, t0-1, b, x0), (D, E))
            for extra in (0, 1, 2, 5, 12):
                t = t0+extra
                power = 2**(extra+t+1)
                k = (-(z+1)*pow(3**b, -1, power)) % power + 2**(3*t+8)
                x = x0+(k << t0)
                endpoint, prefix = forward(z+3**b*k, extra)
                self.assertEqual(prefix, 'O'*extra)
                self.assertGreater(forward(endpoint, t)[0], 2)
                self.assertGreater(x, 2**(3*(t+2)))
                translated, even = inverse_rows(endpoint, t-1, b+extra, x)
                shift = k << (t0-1)
                self.assertEqual(translated, [v+3*shift for v in D])
                self.assertEqual(even, [v+shift for v in E])
                self.assertEqual({v-3*shift: p for v, p in c.shares(translated, t).items()},
                                 word_stats(D, t0)[0])
                singles = [v-3*shift for v in translated if v % 3 == 2
                           and c.simple(c.runs(v, t-1))]
                self.assertEqual(singles, sorted(word_stats(D, t0)[1]))

    def test_first_descent_via_bounded_iteration(self):
        longest = 0
        for start in range(2, 2**20+1):
            v = start
            for i in range(1, 184):
                v = v+(v+1)//2 if v & 1 else v >> 1
                if v < start:
                    longest = max(longest, i)
                    break
            else:
                self.fail(start)
        self.assertEqual(longest, 183)

    def test_invalid_inputs(self):
        for t, x, h in [(9, 3, 3), (10, 1, 3), (10, 15, 2), (10, 15, 10)]:
            with self.assertRaises(ValueError):
                c.sample(t, x, c.P, h)


if __name__ == '__main__':
    unittest.main()
