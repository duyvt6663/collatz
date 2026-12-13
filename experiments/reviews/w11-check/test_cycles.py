"""Run with python3 -m unittest test_cycles."""
import unittest
from fractions import Fraction as F
from cycles import certificate, window_deficit, P, Q


class CycleTests(unittest.TestCase):
    def test_window_count_matches_direct_valuation_words(self):
        # Enumerate each possible exponent sequence on a short window.
        from itertools import product
        length, target = 5, 16
        total = 0
        cuts = sorted({(-i * P) % Q for i in range(length + 1)}) + [Q]
        for z, w in zip(cuts, cuts[1:]):
            width = F(44247 * 2**60 * (7 * (w-z) + 50), 5 * Q)
            for word in product(range(1, 6), repeat=length):
                cost = 0
                for i in range(1, length + 1):
                    turns, phase = divmod(z + i*P, Q)
                    h = turns - sum(word[:i])
                    if h < 0:
                        break
                    cost += int(16*(1-F(1, 2**h))/(1+F(phase+w-z,Q)))
                else:
                    total += max(0, target-cost)*(1+int(width / 2**(sum(word)+1)))
        self.assertEqual(window_deficit(length, target), total)

    def test_both_period_bounds_and_count(self):
        self.assertEqual(certificate(), (217976794617, 1411629234715))
        self.assertEqual(window_deficit(44, 70), 565835263630)
