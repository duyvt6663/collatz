#!/usr/bin/env python3
"""Checks for the exact DP used to reproduce N13's transition deficit."""
from __future__ import annotations

import pathlib
import sys
import unittest
from collections import defaultdict
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import audit_n13 as audit  # noqa: E402


def interval_data(left: int, right: int, transitions: int):
    fs = [(left + j * audit.P) // audit.Q for j in range(transitions + 1)]
    Rs = [right + j * audit.P - audit.Q * fs[j] for j in range(transitions + 1)]
    return fs, Rs


def dp_counts(left: int, right: int, transitions: int, budget: int):
    fs, Rs = interval_data(left, right, transitions)
    dp = {(0, 0): 1}
    for j in range(1, transitions + 1):
        nxt = defaultdict(int)
        delta_f = fs[j] - fs[j - 1]
        for (height, cost), mult in dp.items():
            for H in range(height + delta_f):
                new_cost = cost + audit.transition_cost(H, Rs[j])
                if new_cost < budget:
                    nxt[(H, new_cost)] += mult
        dp = nxt
    return dict(dp), fs, Rs


def direct_counts(left: int, right: int, transitions: int, budget: int):
    """Enumerate every height sequence, then collapse equal (H,cost) states."""
    fs, Rs = interval_data(left, right, transitions)
    out = defaultdict(int)
    max_total_exponent = 0
    max_single_exponent = 0

    def rec(j: int, height: int, cost: int):
        nonlocal max_total_exponent, max_single_exponent
        if j == transitions:
            out[(height, cost)] += 1
            max_total_exponent = max(max_total_exponent, fs[transitions] - height)
            return
        delta_f = fs[j + 1] - fs[j]
        R = Rs[j + 1]
        for H in range(height + delta_f):
            exponent = height + delta_f - H
            new_cost = cost + audit.transition_cost(H, R)
            if new_cost < budget:
                max_single_exponent = max(max_single_exponent, exponent)
                rec(j + 1, H, new_cost)

    rec(0, 0, 0)
    return dict(out), max_total_exponent, max_single_exponent


class TransitionCountTests(unittest.TestCase):
    def test_cost_floor_agrees_with_rational_formula(self):
        for H in range(0, 12):
            for R in [0, 1, 1000, audit.Q, 2 * audit.Q]:
                if H == 0:
                    rational = Fraction(0)
                else:
                    rational = Fraction(
                        16 * ((1 << H) - 1) * audit.Q,
                        (1 << H) * (audit.Q + R),
                    )
                self.assertEqual(audit.transition_cost(H, R), rational.numerator // rational.denominator)

    def test_dp_matches_direct_enumeration_on_five_transitions(self):
        cuts = sorted({(-j * audit.P) % audit.Q for j in range(audit.TRANSITIONS + 1)})
        cuts.append(audit.Q)
        total_paths = 0
        total_states = 0
        observed_max_total = 0
        observed_max_single = 0
        for left, right in zip(cuts, cuts[1:]):
            dp, _, _ = dp_counts(left, right, 5, audit.BUDGET)
            direct, max_total, max_single = direct_counts(left, right, 5, audit.BUDGET)
            self.assertEqual(dp, direct)
            total_states += len(dp)
            total_paths += sum(dp.values())
            observed_max_total = max(observed_max_total, max_total)
            observed_max_single = max(observed_max_single, max_single)
        # N13's reproduction note says five transitions, maximum total
        # exponent eight, and hence every single exponent at most four.
        self.assertEqual(observed_max_total, 8)
        self.assertEqual(observed_max_single, 4)
        self.assertGreater(total_paths, 0)
        self.assertGreater(total_states, 0)

    def test_full_deficit_constant(self):
        deficit, rows = audit.full_deficit()
        self.assertEqual(deficit, audit.DEFICIT_TARGET)
        self.assertEqual(sum(r["deficit_contribution"] for r in rows), deficit)
        self.assertEqual(len(rows), 45)

    def test_backward_deficit_matches_forward(self):
        deficit, rows = audit.full_deficit()
        backward, backward_rows = audit.full_deficit_backward()
        self.assertEqual(backward, deficit)
        self.assertEqual(
            backward_rows, [r["deficit_contribution"] for r in rows]
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
