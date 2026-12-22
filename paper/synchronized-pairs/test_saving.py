"""Budget ranges, label weights and passing allocations on the same population."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .saving import external_rows, summarize, visit_rows
    from .visits import Row, Supply
else:
    from saving import external_rows, summarize, visit_rows
    from visits import Row, Supply


class SavingTest(unittest.TestCase):
    def test_checked_joint_allocation_blocks_the_trial_gain(self):
        tests = [(1, F(22)), (2, F(24))]
        groups = [(41, 11, 18), (41, 23, 18)]
        factor = F("1.01")
        rows = visit_rows(groups, tests, factor)
        r = summarize(rows, baseline=F(".0005"), discard=0)
        self.assertEqual(r["status"], "needs_transfer")
        self.assertEqual(r["allocation"], "checked")
        self.assertEqual(r["assessment"], "allocation_blocks_target")
        self.assertEqual(r["trial_saving_lower"], F(6265**2-4556**2, 6265**2+752**2))
        self.assertEqual(r["range_saving_lower"], F(6265**2-6164**2, 6265**2+752**2))
        self.assertEqual(r["allocation_ceiling"], r["range_saving_lower"])
        self.assertTrue(r["trial_fits"])
        self.assertFalse(r["range_fits"])
        self.assertIsNone(r["required_coverage"])
        starts = set()
        for (h, v, j), record in zip(groups, rows):
            supply = Supply(Row(h, v, j, coefficients=()), integral=False)
            self.assertTrue(starts.isdisjoint(supply.paths))
            starts.update(supply.paths)
            supply.check_allocation(record["witness"], [(k, b*factor) for k,b in tests])
            self.assertEqual(record["passing"], sum(record["witness"].values()))

    def test_repeated_label_and_unchanged_part(self):
        r = summarize(external_rows([("x", "2", "0", "1", "1"),
                                     ("x", "1", "1", "1", "1"),
                                     ("y", "4", "4", "4", "4")]))
        self.assertEqual(r["old_square_bounds"], [25, 25])
        self.assertEqual(r["coverage_lower"], F(9, 25))
        self.assertEqual(r["label_loss"], F(1, 3))
        self.assertEqual(r["range_saving_lower"], F(1, 5))
        self.assertEqual(r["allocation"], "supplied")
        self.assertEqual(r["assessment"], "missing_scale_bounds")

    def test_incomplete_witness_is_never_treated_as_zero(self):
        parts = [("x", "3", "1", "1", "1"), ("y", "4", "1", "1", "?")]
        r = summarize(external_rows(parts), baseline=F(".0005"), discard=0)
        self.assertTrue(r["range_fits"])
        self.assertIsNone(r["allocation_ceiling"])
        self.assertEqual(r["assessment"], "missing_allocation")

    def test_exact_equality_and_unresolved_interval(self):
        for limit, decision in [("1", "sufficient_if_uniform"), ("2", "unresolved")]:
            rows = external_rows([("x", "2", "1", limit, "1")])
            r = summarize(rows, baseline=1, discard=F(1, 2), target=1)
            self.assertEqual(r["assessment"], decision)
            self.assertEqual(r["allocation_ceiling"], F(3, 4))

    def test_intervals_do_not_create_credit_for_slack(self):
        # Compare the report against every possible pair of old optima.
        for x, y in product(range(4), repeat=2):
            rows = [dict(label="x", old_low=x, old_high=4, trial=1, limit=2, passing=1),
                    dict(label="y", old_low=y, old_high=4, trial=2, limit=3, passing=2)]
            r = summarize(rows)
            for a, b in product(range(max(x, 1), 5), range(max(y, 2), 5)):
                s = a*a+b*b
                self.assertLessEqual(r["range_saving_lower"], 1-F(min(a,2)**2+min(b,3)**2, s))
                self.assertGreaterEqual(r["allocation_ceiling"], 1-F(5, s))
                d = r["label_loss"]
                share = ((a*a if a-2 >= a*d else 0)+(b*b if b-3 >= b*d else 0))
                self.assertLessEqual(r["coverage_lower"], F(share, s))

    def test_inconsistent_inputs(self):
        for parts in [[("a","2","1","1","2")], [("a","2","2","1","1")],
                      [("a","0","0","0","0")], [("a","1","1","2","?")]]:
            with self.assertRaises(ValueError):
                summarize(external_rows(parts))
        for groups in [[(13,5318,6)]*2, [(13,5318,6),(41,11,18)]]:
            with self.assertRaises(ValueError):
                visit_rows(groups, [(1, F(1)), (2, F(1))], F(1))


if __name__ == "__main__":
    unittest.main()
