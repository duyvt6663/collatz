"""Independent checks on the prefix counts and entry-time multiplicity."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

import contacts as ct
import lifts
import scale


class ScaleTest(TestCase):
    def test_interval_parities_and_repeats(self):
        repeated_failure = False
        for n in range(1, 14):
            for entry in (True, False):
                for L in (2, 8):
                    small, rises = scale.relaxed_rule(n, L, entry)
                    need = L**3*scale.weight(n)*(n+1 if entry else 1)
                    R = small//n**2
                    self.assertLess((R-1)**3, need)
                    self.assertGreaterEqual(R**3, need)
                    count = 0
                    for x in range(1, 2**n, 2):
                        y = x
                        j = 0
                        good = True
                        for i in range(1, n+1):
                            j += y%2
                            y = ct.step(y)
                            k = j.bit_length()
                            term = 27**j*L**3*2**(k-1)*k*(k+1)*(i+1 if entry else 1)
                            if 8**i*n**3 >= (n+1)**3*term:
                                good = False
                                break
                        count += good
                        if not good and ct.height(x, n, L, not entry):
                            self.assertLessEqual(x, small)
                            repeated_failure = True
                    self.assertEqual(count, scale.word_count(rises))
        self.assertTrue(repeated_failure)

    def test_periodic_suffixes(self):
        # Arbitrary periodic edge parities, with both possible initial trits.
        for length in range(13):
            for edges in product((0, 1), repeat=length):
                for start in (1, 2):
                    residue = start
                    rivals = 0
                    for odd in edges:
                        residue = 2 if odd else (2*residue)%3
                        rivals += residue == 2
                    self.assertLessEqual(1+rivals,
                                         scale.entry_cap(1+length, sum(edges)))

    def test_actual_entry_labels(self):
        for z in (1, 2):
            pool = [(z, 0, (z, 0, 0))]
            for t in range(20):
                seen = defaultdict(set)
                previous = []
                for y, j, label in pool:
                    seen[j].add(label)
                    for x in ct.parents(y):
                        w, h, k = label
                        new = (x, 0, 0) if x <= 2 else (w, h+1, k+(x%2))
                        previous.append((x, j+x%2, new))
                for j, labels in seen.items():
                    self.assertLessEqual(len(labels), scale.entry_cap(t, j))
                pool = previous

    def test_first_failure(self):
        for n in range(1, 8):
            for digits in product("01", repeat=n):
                test = "".join(digits)
                count = 0
                A, cost = scale.first_failure(test)
                prices = {}
                for x in range(1, 2**n+1):
                    y, j = x, 0
                    for i, bit in enumerate(test, 1):
                        j += y%2
                        y = ct.step(y)
                        if j >= test[:i].count("1"):
                            continue
                        self.assertEqual(bit, "1")
                        t = test[:i-1].rfind("1")+1
                        z = x
                        for _ in range(t):
                            z = ct.step(z)
                        self.assertEqual(z, 2**(i-t)*y)
                        self.assertLessEqual(F(2**i*y, 3**j)-x, A)
                        prices[i] = (1+(t+j)//2)*F(3**j, 2**i)**3
                        break
                    else:
                        count += 1
                self.assertEqual(count, scale.word_count(test))
                self.assertEqual(cost, sum(prices.values()))

    def test_certificate_by_subtraction(self):
        # Independent count by removing entire subtrees at the first failure.
        from math import comb
        cuts = []
        total = 2**104
        for i, bit in enumerate(scale.RISES, 1):
            if bit == "1":
                j = len(cuts)
                hits = comb(i, j)-sum(value*comb(i-t, j-k)
                                       for k, (t, value) in enumerate(cuts))
                total -= hits*2**(104-i)
                cuts.append((i, hits))
        self.assertEqual(total, scale.peak_certificate()[0])
        self.assertEqual(len(list(scale.interval_table())), 4)


class LiftTest(TestCase):
    def test_examples(self):
        expected = {
            None: (7, 21, 1580927, 3376454, 1480447),
            24: (20, 34, 4873217048447, 10407935239214, 23448256511),
            96: (24, 38, 818939744718719, 1749044161816250, 778362159103),
        }
        for A, row in expected.items():
            self.assertEqual(lifts.replay(7, 1, A), row)
            for a in (7, 8, 9, 10, 39, 80):
                for b in (1, 2, 3, 9):
                    d, age, x, v, z = lifts.replay(a, b, A)
                    y = ct.step(x)
                    for _ in range(a+1):
                        y = ct.step(y)
                    self.assertEqual(y, 2*v+1)
                    for _ in range(age):
                        z = ct.step(z)
                    self.assertEqual(z, v)
                    B = (a+1)//2
                    for j in range(1, d+1):
                        ratio = F(3, 2)**j/2**B
                        if A is None:
                            passes = ratio > 1
                        else:
                            passes = ratio**3 >= A**3*scale.weight(j)
                        self.assertEqual(passes, j == d)

    def test_full_inverse_lists(self):
        # No pruning. Check every rival and its true odd count.
        for a in range(7, 15):
            for b in range(1, 5):
                d, age, x, v, z = lifts.replay(a, b)
                u = (x+1)//2**a
                pool = [(v, 0)]
                first = {}
                for t in range(age+1):
                    small = []
                    for y, k in pool:
                        if y < x:
                            small.append((y, k))
                        if k <= a:
                            first[k] = min(first.get(k, (t, y)), (t, y))
                    self.assertEqual(small, [(z, a+d)] if t == age else [])
                    if t < age:
                        pool = [(w, j+w%2) for y, j in pool for w in ct.parents(y)]
                self.assertEqual(first[0], (0, v))
                self.assertEqual(first[1], (1, (2*v-1)//3))
                self.assertEqual(first[2], (5, 4*3**(a-2)*u-3))
                for k in range(3, a+1):
                    B = (k+1)//2
                    state = 2**(k+B)*3**(a-k)*u-(7 if k%2 else 5)
                    self.assertEqual(first[k], (k+3+B, state))

    def test_adjacent_binary_lifts(self):
        for a in range(7, 11):
            for b in range(1, 5):
                _, age, x, v, _ = lifts.replay(a, b)
                # Increase u by 2**(b+4). All binary tests persist.
                cutoff = x+2**(a+b+4)
                pool = [v+3**a*2**(b+1)]
                for _ in range(age+1):
                    self.assertGreaterEqual(min(pool), cutoff)
                    pool = [z for y in pool for z in ct.parents(y)]
