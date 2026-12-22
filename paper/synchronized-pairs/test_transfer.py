"""Independent arithmetic and endpoint checks for §16."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import unittest

if __package__:
    from .transfer import assess, fits, phi, powers, profile, required_coverage
    from .visits import Row, Supply, comparison
else:
    from transfer import assess, fits, phi, powers, profile, required_coverage
    from visits import Row, Supply, comparison


class TransferTest(unittest.TestCase):
    def test_parts_are_added_before_squaring(self):
        for a, b, c in product(range(4), range(5), range(6)):
            groups = [("x", 3, a), ("x", 4, b), ("y", 5, c)]
            p = profile(groups)
            exact = 1-F((a+b)**2+c**2, 74)
            self.assertEqual(p["saving"], exact)
            self.assertLessEqual(p["coverage"]*phi(p["loss"]), exact)
            self.assertLessEqual(p["part_threshold_saving"], exact)
            self.assertEqual(p["deficit_square"], F((7-a-b)**2+(5-c)**2, 74))
        p = profile([("x", 3, 0), ("x", 7, 7)], F(1))
        self.assertEqual(p["coverage"], 0)
        self.assertEqual(p["part_coverage"], F(3, 10))

    def test_dilution_and_replication(self):
        for n in (1, 10, 10000):
            p = profile([("x", 6265, 4556), ("z", n*6265, n*6265)])
            self.assertEqual(p["coverage"], F(1, 1+n*n))
            self.assertEqual(p["saving"], phi(F(1709, 6265))/(1+n*n))
            self.assertEqual(profile([("x", n*6265, n*4556)])["saving"], phi(F(1709, 6265)))

    def test_required_coverage(self):
        a, b, t = F(1709, 6265), F(".0005"), F(".00030472")
        p = F(3832391969, 4623272250)
        self.assertEqual(required_coverage(b, 0, t, a), [p, p])
        self.assertTrue(fits(b, 0, t, p*phi(a)))
        self.assertFalse(fits(b, 0, t, (p-F(1, 10**30))*phi(a)))
        self.assertIsNone(required_coverage(b, 0, t, F(101, 6265)))
        for e in (F(".00001"), F(".001"), F(".002")):
            lo, hi = required_coverage(b, e, t, F(1))
            self.assertFalse(fits(b, e, t, lo))
            self.assertTrue(fits(b, e, t, hi))
            self.assertLessEqual(hi-lo, F(1, 10**15))

    def test_zero_and_equality(self):
        self.assertEqual(required_coverage(0, 1, 1, 0), [0, 0])
        self.assertIsNone(required_coverage(0, 2, 1, 1))
        self.assertIsNone(required_coverage(1, 0, 0, 0))
        self.assertEqual(required_coverage(1, 1, 1, 1), [1, 1])
        self.assertEqual(required_coverage(4, 1, 4, 1), [F(3, 4)]*2)
        self.assertFalse(fits(4, 0, 1, 0))

    def test_repair(self):
        args = dict(loss=F(1, 2), coverage=F(1, 4), baseline=F(".0005"), discard=0)
        r = assess(**args, repair=F(1, 4))
        self.assertEqual(r["status"], "needs_transfer")
        self.assertEqual(r["coverage_ceiling"], F(1, 4))
        self.assertFalse(r["repair_ceiling_fits"])
        self.assertEqual(assess(**args, repair=F(1, 5))["status"], "inconsistent_bounds")
        p = assess(groups=[("a", 6, 3), ("b", 8, 8)], repair=F(3, 10))
        self.assertEqual(p["status"], "needs_transfer")
        self.assertEqual(p["deficit_square"], F(9, 100))

    def test_powers(self):
        a = F(".000147")
        self.assertEqual(powers(a, 0)["covered_square_over_C_exponent"], F("-.000294"))
        self.assertTrue(powers(a, a/2)["vanishing_share_of_C"])
        self.assertFalse(powers(a, a)["vanishing_share_of_C"])
        self.assertFalse(powers(a, 2*a)["vanishing_share_of_C"])

    def test_reject_invalid_bounds(self):
        for args in (dict(loss=1, baseline=1), dict(loss=1, coverage=2),
                     dict(groups=[("a", 1, 2)]), dict(groups=[("a", 0, 0)]),
                     dict(groups=[("a", 1, 1)], coverage=1)):
            with self.assertRaises(ValueError):
                assess(**args)


class BudgetTest(unittest.TestCase):
    def test_jump(self):
        row = Row(coefficients=())
        s = Supply(row, integral=False)
        tests = [(1, F(22)), (2, F(24))]
        r = F(3952453366989886117, 3951802023409832922)
        result = comparison(s, tests, compare=True, relax=F("1.01"))
        self.assertEqual(result["relative_loss_lower"], F(1709, 6265))
        self.assertEqual(result["box_loss_lower"], F(101, 6265))
        step = result["sensitivity"]
        self.assertEqual(step["first_factor"], r)
        self.assertTrue(step["independent_factors"])
        self.assertEqual((step["bits"], step["start"]), (1, 57545))
        self.assertEqual((step["strict_upper"], step["jump_lower"], step["jump_upper"]),
                         (4556, 6164, 6164))
        costs = s.check_allocation(step["relaxed"]["witness"], [(1, 22*r), (2, F(24))])
        for k in (1, 2):
            self.assertEqual(max(v for (i, x), v in costs.items() if i == k), 22*r)

        # Independent upper calculation. Use child capacities from the bottom
        # up and scan every date, without Supply.rank, chain, prune or demands.
        @lru_cache(None)
        def cap(xs):
            return row.upper(xs)[row.root]

        def minimum(x, xs, k):
            def term(i, v, j):
                ys = frozenset(y for y in xs if row.paths[y][i] == (v, j)
                               and (x-y) % 2**k == 0)
                return F(2**i, 3**j * cap(ys))
            return sum(term(i, *label) for i, label in enumerate(row.paths[x][:-1]))

        def prune(xs, bits):
            while True:
                new = frozenset(x for x in xs if all(
                    minimum(x, xs, k) <= b*F("1.01") for k, b in tests if k in bits))
                if xs == new:
                    return new
                xs = new

        a = prune(frozenset(row.eligible), (1, 2))
        self.assertEqual(a, prune(frozenset(row.eligible), (2,)))
        self.assertEqual(len(a), 34)
        x, y = 58913, 58919
        for z, group, bound in ((x, {x}, 110), (y, {y, 59051}, 369)):
            cost = F(0)
            for i, label in enumerate(row.paths[z][:-1]):
                ys = frozenset(w for w in a if row.paths[w][i] == label and (z-w) % 4 == 0)
                limit = min(cap(ys), bound) if ys <= group else cap(ys)
                cost += F(2**i, 3**label[1]*limit)
            self.assertGreater(cost, 24*F("1.01"))
        self.assertEqual(cap(frozenset({x, y, 59051})), 450)
        self.assertEqual([cap(prune(a-{z}, (2,))) for z in (x, y)], [5755, 6265])
        left, right = [prune(a-{z}, (1, 2)) for z in (x, y)]
        self.assertEqual((cap(left), cap(right)), (4556, 6164))
        self.assertEqual(minimum(57545, right, 1), 22*r)
        self.assertEqual(cap(prune(right-{57545}, (1, 2))), 4556)
        w = s.fill(sorted(right, key=lambda x: (-max(minimum(x, right, k)/b
                                                     for k, b in tests), x)))
        self.assertEqual(sum(w.values()), 6164)
        s.check_allocation(w, [(1, 22*r), (2, F(24))])

    def test_unchanged_group(self):
        s = Supply(Row(41, 23, 18, coefficients=()), integral=False)
        result = comparison(s, [(1, F(22)), (2, F(24))], compare=True, relax=F("1.001"))
        self.assertEqual(result["loss_lower"], 0)
        self.assertEqual(result["joint"]["lower"], 752)
        self.assertEqual(result["sensitivity"]["status"], "constant")


if __name__ == "__main__":
    unittest.main()
