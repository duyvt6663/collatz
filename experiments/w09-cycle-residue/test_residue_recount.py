#!/usr/bin/env python3
"""Tests for the W09 residue-aware N13 recount."""

from __future__ import annotations

import itertools
import unittest
from collections import defaultdict

import residue_recount as R


def generic_baseline(z: int, w: int, n: int, cap: int):
    f = [(z + j * R.P) // R.Q for j in range(n + 1)]
    Rr = [z + j * R.P - R.Q * f[j] + (w - z) for j in range(n + 1)]
    st = {(0, 0): 1}
    for j in range(1, n + 1):
        df = f[j] - f[j - 1]
        nxt = defaultdict(int)
        for (h, c), mult in st.items():
            for H in range(h + df):
                cc = c + R.transition_cost(H, Rr[j])
                if cc < cap:
                    nxt[(H, cc)] += mult
        st = nxt
    return dict(st)


def generic_residue(z: int, w: int, n: int, k: int, cap: int):
    f = [(z + j * R.P) // R.Q for j in range(n + 1)]
    Rr = [z + j * R.P - R.Q * f[j] + (w - z) for j in range(n + 1)]
    st = {(0, 0, k): 1}
    for j in range(1, n + 1):
        df = f[j] - f[j - 1]
        nxt = defaultdict(int)
        for (h, c, p), q in st.items():
            for H in range(h + df):
                a = h + df - H
                cc = c + R.transition_cost(H, Rr[j])
                if cc >= cap:
                    continue
                if p == 0:
                    nxt[(H, cc, 0)] += q
                elif a < p:
                    nxt[(H, cc, p - a)] += q
                else:
                    nxt[(H, cc, 0)] += q
        st = nxt
    # For this test, aggregate over precision bits.  Summing q recovers the
    # number of distinct exponent-prefix walks, not the number of low residues.
    out = defaultdict(int)
    for (h, c, p), q in st.items():
        out[(h, c)] += q
    return dict(out)


def brute_exponent_walks(z: int, w: int, n: int, cap: int):
    f = [(z + j * R.P) // R.Q for j in range(n + 1)]
    Rr = [z + j * R.P - R.Q * f[j] + (w - z) for j in range(n + 1)]
    out = defaultdict(int)
    amax = 2 * n + 2
    for seq in itertools.product(range(1, amax + 1), repeat=n):
        h = c = 0
        ok = True
        for j, a in enumerate(seq, start=1):
            H = h + f[j] - f[j - 1] - a
            if H < 0:
                ok = False
                break
            cc = c + R.transition_cost(H, Rr[j])
            if cc >= cap:
                ok = False
                break
            h, c = H, cc
        if ok:
            out[(h, c)] += 1
    return dict(out)


class TestBaseline(unittest.TestCase):
    def test_reviewed_deficit_exactly(self):
        result = R.run_recount(None)
        self.assertEqual(result["deficit"], 565_835_263_630)
        self.assertEqual(result["retained_paths"], 61_132_963_477)
        self.assertEqual(result["ones_part"], 348_599_825_902)
        self.assertEqual(result["w_part"], 217_235_437_728)
        c = R.final_constant(result["deficit"])["c"]
        self.assertLess(c, R.TARGET_COEF)
        self.assertGreater(c, R.TARGET_COEF - 1)


class TestResidueInvariance(unittest.TestCase):
    def test_full_recount_all_k_matches_baseline(self):
        base = R.run_recount(None)
        for k in (12, 16, 20, 24, 28, 32):
            with self.subTest(k=k):
                got = R.run_recount(k)
                self.assertEqual(got["deficit"], base["deficit"])
                self.assertEqual(got["retained_paths"], base["retained_paths"])
                self.assertEqual(got["ones_part"], base["ones_part"])

    def test_small_windows_match_bruteforce(self):
        z, w = R.intervals()[0]
        for n in (1, 2, 3, 4, 5):
            reference = brute_exponent_walks(z, w, n, R.CAP)
            with self.subTest(n=n, mode="baseline"):
                self.assertEqual(generic_baseline(z, w, n, R.CAP), reference)
            for k in (1, 2, 3, 5, 8, 12):
                with self.subTest(n=n, k=k):
                    self.assertEqual(generic_residue(z, w, n, k, R.CAP), reference)


class TestResidueRealisation(unittest.TestCase):
    def test_each_exponent_sequence_has_one_start_class(self):
        """Every positive exponent sequence has exactly one odd x0 mod 2^(s+1)
        satisfying the exact shortcut valuations and odd intermediate values."""
        checked = 0
        for n in (1, 2, 3, 4):
            for seq in itertools.product(range(1, 5), repeat=n):
                s = sum(seq)
                if s > 13:
                    continue
                good = []
                for x0 in range(1, 1 << (s + 1), 2):
                    x = x0
                    ok = True
                    for a in seq:
                        num = 3 * x + 1
                        if num & ((1 << a) - 1):
                            ok = False
                            break
                        x >>= a
                        if x % 2 == 0:
                            ok = False
                            break
                    if ok:
                        good.append(x0)
                self.assertEqual(len(good), 1,
                                 msg=f"seq={seq}, s={s}, good={good}")
                checked += 1
        self.assertGreater(checked, 20)


if __name__ == "__main__":
    unittest.main(verbosity=2)
