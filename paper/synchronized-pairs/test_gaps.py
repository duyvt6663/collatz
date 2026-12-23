"""Direct checks of integer order, cutoff error, and persistent forward tests."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import gaps as g
    from .mergers import inverse_starts, trajectory
else:
    import gaps as g
    from mergers import inverse_starts, trajectory


def signature(x, t, r):
    e = g.gaps(x, t)
    return (e[0] % 2, *(e[i] % (2*3**(i-1)) for i in range(1, r+1)), *e[r+1:])


class GapTest(unittest.TestCase):
    def test_cutoff_from_each_member(self):
        # Partition the full inverse list by the fixed even runs, independently of star.
        for t, z, b in [(9, 11, 3), (17, 11, 5), (35, 29, 2), (41, 11, 18),
                        (22, 8, 4), (34, 14, 3), (13, 200, 5)]:
            starts = sorted(inverse_starts(t, z, b))
            self.assertTrue(starts)
            for r in range(1, min(b, 4)+1):
                cells = defaultdict(list)
                for x in starts:
                    cells[signature(x, t, r)].append(x)
                for vs in cells.values():
                    hist = [0]*3
                    for x in vs:
                        obj = g.GapClass(x, t, r)
                        self.assertEqual(obj.star, vs[0])
                        self.assertEqual(obj.table[r][obj.A], len(vs))
                        self.assertEqual(obj.through(x-1), hist)
                        hist[x % 3] += 1
                        self.assertEqual(obj.through(x), hist)
                    self.assertLessEqual(max(hist)-min(hist), 1)
                    self.assertEqual(obj.report(vs[-1], vs[-1])["size"], 1)

    def test_sharp_threshold_and_deletions(self):
        a, b = g.boundary_example()
        self.assertEqual((a["size"], a["through"]), (51, [16, 17, 18]))
        self.assertEqual((b["size"], b["through"]), (54, [17, 18, 19]))
        self.assertEqual(b["favorable_fraction"], g.C0)
        self.assertEqual(g.GapClass(110714712320, 35, 2).star, 107374182400)
        # Deleting arbitrary members can leave 52 favorable points.
        star = 25*2**62
        row = [v for v in inverse_starts(65, 29, 2)
               if signature(v, 65, 2) == signature(star, 65, 2)]
        self.assertEqual((len(row), sum(v % 3 == 2 for v in row)), (187, 63))

    def test_large_class_needs_no_full_enumeration(self):
        start = 2**4000 * 3
        obj = g.GapClass(start, 4040, 8)
        whole = obj.through(2**4100)
        self.assertGreater(sum(whole), 10**9)
        self.assertEqual(sum(whole), obj.table[obj.r][obj.A])
        self.assertLessEqual(max(whole)-min(whole), 1)
        self.assertEqual(obj.through(start)[start % 3], 1)
        self.assertEqual(sum(obj.through(start)), 1)

    def test_short_prefix_certificate(self):
        result = g.prefix_certificate()
        self.assertEqual([d["checked"] for d in result], [11556, 39408, 80160])
        self.assertEqual([d["maximum"] for d in result], [35, 48, 48])
        self.assertEqual([d["maximum_from_52"] for d in result], [-16, 0, 0])
        self.assertEqual([d["last_positive"] for d in result], [34, 51, 51])
        # For the r=2 proof test every full-block and inner remainder modulo 3.
        for s, h, a, b, j in product((-1, 1), (-1, 1), range(3), range(3), range(3)):
            cells = Counter((i*s+k*h) % 3 for i in range(a+1) for k in range(b))
            cells.update((i*s+b*h) % 3 for i in range(j))
            self.assertLessEqual(3*max(cells.values(), default=0)-sum(cells.values()), 3)

    def test_numerical_estimates(self):
        claims = [(".00288", ".000777"), (".000225", ".000347"),
                  (".00000333", ".00000513"), (".0000251", ".0000387"),
                  (".0000555", ".0000857"), (".00000361", ".00000554")]
        for inputs, (signed, common) in zip(g.ROWS, claims):
            row = g.bound(*inputs)
            self.assertGreater(row["signed_lower"], F(signed))
            self.assertGreater(row["common_mass_lower"], F(common))
            self.assertGreater(row["paired_lower"], F(common)**2)
            s = inputs[0]
            for x in (F(1, 2), F(3, 2)+F(1, 2*g.FLOOR)):
                upper = g.upper_power(x, s)
                self.assertGreaterEqual(upper**s.denominator, x**s.numerator)
                self.assertLess((upper-F(1, 10**24))**s.denominator, x**s.numerator)
        self.assertFalse(g.bound(F(3, 2), 1, 1, F(".34"))["positive"])

    def test_fixed_list_examples(self):
        a = g.sample(9, 200)
        self.assertFalse(a["survives"])
        self.assertEqual((a["square"], a["full"], a["kept"]), (449, F(207, 10), F(1177, 50)))
        self.assertEqual((a["prefix_pairs"], a["common_pairs"], a["odd_pairs"]), (149, 143, 87))
        row = next(v for v in a["labels"] if v["label"] == (8, 3))
        self.assertEqual((row["starts"], row["passed"], row["retained"]), (6, [227], []))
        self.assertEqual(g.gaps(227, 8), [0, 0, 6])
        self.assertEqual((a["edge"]["original"], a["edge"]["improved"]), (F(759, 25), F(736, 25)))
        self.assertEqual(g.sample(7, 53)["edge"]["positions"], [4])
        for t, X in [(14, 81), (62, 31), (72, 199)]:
            v = g.sample(t, X)
            labels = Counter(trajectory(x, t)[-1] for x in range(1, X+1))
            self.assertEqual(v["square"], sum(n*n for (z, _), n in labels.items() if z > 2))
            for a in v["labels"]:
                z, b = a["label"]
                members = [x for x in inverse_starts(t-1, z, b-1) if x <= v["Y"]]
                for v0 in a["passed"]:
                    self.assertEqual(v0 % 3, 2)
                    bits = lambda x: [u % 2 for u, _ in trajectory(x, t)[:-1]]
                    word = bits(v0)
                    for i in range(1, t+1):
                        if sum(word[:i]) < 2:
                            continue
                        same = [x for x in members if bits(x)[:i] == word[:i]]
                        self.assertGreater(50*sum(x % 3 == 2 for x in same), 17*len(same))

    def test_pointwise_inequalities(self):
        for s, r, k, c in g.ROWS:
            for X in (27, 81, 150, 201):
                a = g.sample(max(24, 3**r+2*k), X, r, k, c)
                self.assertGreaterEqual(a["prefix_pairs"], a["common_pairs"])
                self.assertGreaterEqual((1-c)*a["prefix_pairs"], a["kept"])
        for y in range(1, 3000):
            for j in range(2, y.bit_length()):
                v = (y >> j) << j
                self.assertEqual((y >> (j-2)) % 8 == 4,
                                 v % (2**(j+1)) == 2**j and y < v+2**(j-2))

    def test_finite_forcing_with_arrivals(self):
        a = g.sample(72, 199)
        self.assertTrue(all(trajectory(v["label"][0], 7)[-1][0] <= 2
                            for v in a["labels"]))
        self.assertEqual([v["forced"] for v in a["labels"]], [1, 2, 0, 0, 0])
        self.assertEqual((a["forced_pairs"], a["forced_odd_pairs"], a["forced_support"]),
                         (11, 5, 25))
        self.assertEqual((a["common_pairs"], a["odd_pairs"], a["actual_support"]),
                         (21, 16, 28))
        for t, X in [(9, 200), (14, 81), (70, 110), (72, 199), (62, 31)]:
            a = g.sample(t, X)
            for row in a["labels"]:
                z, b = row["label"]
                wanted = sum(trajectory(x, t-j-1)[-1] == (z, b-1)
                             for j in (6, 18, 54) if j < t
                             for x in range(1, (a["Y"] >> j)+1))
                self.assertEqual(row["shorter"], wanted)
                self.assertLessEqual(row["forced"], len(row["retained"]))
            self.assertEqual(a["residual_square"], a["square"]-F(33, 25)*a["common_pairs"]
                             +F(33, 50)**2*a["odd_pairs"])
            self.assertLessEqual(a["residual_square"], a["budget_square"])

    def test_two_caps_and_strict_boundaries(self):
        for mass, lower in [(".00077724", ".98713"), (".000778", ".20764"),
                            (".0008", ".00919"), ("1", ".00115975")]:
            u, p = F(mass), F(lower)
            row = g.coverage(u, p)
            self.assertTrue(row["excludes_if_uniform"])
            f = row["strict_support_floor"]
            self.assertGreater(f, p)
            self.assertTrue(g.coverage(u, f)["excludes_if_uniform"])
            self.assertFalse(g.coverage(u, f+F(".0000001"))["excludes_if_uniform"])
        self.assertTrue(g.coverage(F(".000778"), F(".20"))["excludes_if_uniform"])
        self.assertFalse(g.coverage(F(".000778"), F(".21"))["excludes_if_uniform"])
        self.assertIsNone(g.coverage(F(".0007772374"), F(1))["strict_support_floor"])
        self.assertEqual(g.coverage(F(1), F(0))["maximum_gain"], 0)
        with self.assertRaises(ValueError):
            g.coverage(F(1), F(2))
        # Four equally weighted labels. At attainable caps the bound is attained.
        d = F(33, 50)
        for count in range(1, 5):
            for level in range(1, 5):
                caps = g.coverage(F(count*level, 16), F(count, 4))
                choices = (v for v in product(range(5), repeat=4)
                           if sum(v) <= count*level and sum(map(bool, v)) <= count)
                best = max(sum(1-(1-d*x/4)**2 for x in v)/4 for v in choices)
                self.assertEqual(best, caps["maximum_gain"])

    def test_reject_bad_data(self):
        for fields in [(0, 9, 1), (17, -1, 1), (8, 2, 1), (9, 3, 0)]:
            with self.assertRaises(ValueError):
                g.GapClass(*fields)
        with self.assertRaises(ValueError):
            g.GapClass(11, 4, 1).report(2, 3)
        for args in [(F(1), 1, 2, F(".34")), (F(3, 2), 3, 1, F(".35")),
                     (F(3, 2), 1, 1, F(".41"))]:
            with self.assertRaises(ValueError):
                g.bound(*args)
        with self.assertRaises(ValueError):
            g.sample(4, 10)


if __name__ == "__main__":
    unittest.main()
