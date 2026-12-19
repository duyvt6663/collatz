"""Tests for tools/kill_test.py. Run: python3 -B -m unittest discover -s tools -p 'test_kill_test.py'"""
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kill_test as kt  # noqa: E402
import kill_test_history as hist  # noqa: E402


class Adversaries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.traj = kt.trajectory_samples(4, 200, 128, 7)
        cls.cyc = kt.cycle_samples(6, 7)

    def test_real_stretches_follow_3n_plus_1(self):
        for o in self.traj["real"]:
            for t in range(o.n):
                self.assertEqual(o.values[t + 1], kt.Orbit.step(o, o.values[t]))

    def test_shuffled_keeps_counts_and_leaves_the_integers(self):
        for real, fake in zip(self.traj["real"], self.traj["shuffled"]):
            self.assertEqual(sorted(real.parity), sorted(fake.parity))
            self.assertTrue(any(isinstance(v, Fraction) for v in fake.values))

    def test_broken_link_is_legal_except_at_the_joins(self):
        o = self.traj["broken-link"][0]
        bad = [t for t in range(o.n) if o.values[t + 1] != o.step(o.values[t])]
        self.assertTrue(bad)
        self.assertLessEqual(len(bad), o.n // 10)

    def test_rational_cycles_close_and_are_not_integers(self):
        for o in self.cyc["rational"]:
            last = kt.run_formal(o.values[0], o.parity)[-1]
            self.assertEqual(last, o.values[0])
            self.assertIsInstance(o.values[0], Fraction)

    def test_mirror_has_the_cycles_through_5_and_17(self):
        periods = {o.values[0]: o.n for o in self.cyc["mirror"]}
        self.assertEqual(periods, {5: 3, 17: 11})

    def test_other_rule_cycles_are_real_cycles_of_their_map(self):
        self.assertTrue(self.cyc["other-rule"])
        for o in self.cyc["other-rule"]:
            x = o.values[0]
            for _ in range(o.n):
                x = o.step(x)
            self.assertEqual(x, o.values[0])


class Verdicts(unittest.TestCase):
    def test_density_statistic_is_dead(self):
        data = kt.trajectory_samples(8, 300, 128, 3)
        r = kt.evaluate(lambda s: s.odd / s.n, data)
        self.assertEqual(r["verdict"], "dead")
        self.assertIn("shuffled", r["flagged"])

    def test_farey_side_alone_is_dead_on_cycles(self):
        r = kt.evaluate(lambda c: 2 ** c.n > 3 ** c.odd, kt.cycle_samples(8, 3), "cycle")
        self.assertIn("rational", r["flagged"])
        self.assertNotIn("mirror", r["flagged"])

    def test_exact_steps_survive(self):
        data = kt.trajectory_samples(8, 300, 128, 3)
        r = kt.evaluate(hist.s2_one_sided_integer_path, data)
        self.assertEqual(r["verdict"], "survives")
        self.assertEqual(r["real"]["passed"], 8)

    def test_history_hits_all_killed_and_spares_survivors(self):
        out = hist.run(samples=8, length=400)
        self.assertTrue(all(r["hit"] and r["matches_history"] for r in out["killed"]))
        self.assertTrue(all(not r["flagged"] for r in out["survived"]))


class MaxGain(unittest.TestCase):
    def test_lead_case_is_dead(self):
        r = kt.max_gain(0.01743, 9.3e-11)
        self.assertEqual(r["verdict"], "dead")
        self.assertAlmostEqual(r["needed_uses"], 0.01743 / 9.3e-11)

    def test_formula_maximum(self):
        r = kt.max_gain(0.01, expr="d*(0.02-d)", over="d=0:0.02")
        self.assertAlmostEqual(r["best_gain"], 1e-4)
        self.assertAlmostEqual(r["at"], 0.01)
        self.assertEqual(r["verdict"], "partial")

    def test_could_close(self):
        self.assertEqual(kt.max_gain(0.01, 0.02)["verdict"], "could close")

    def test_must_state_a_gain(self):
        with self.assertRaises(SystemExit):
            kt.max_gain(0.01)


if __name__ == "__main__":
    unittest.main()
