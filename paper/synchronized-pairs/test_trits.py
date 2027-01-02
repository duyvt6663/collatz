"""Independent finite checks for the trit comparisons."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import unittest

if __package__:
    from . import trits as tr
else:
    import trits as tr


class TritTest(unittest.TestCase):
    def test_fixed_lag_window_sign(self):
        """Three trit-balanced intervals can reverse the full comparison."""
        def path(x):
            x, j = F(x), 0
            out = [(x, j)]
            for _ in range(16):
                bit = x.numerator % 2
                x = (3**bit*x+bit)/2
                j += bit
                out.append((x, j))
            return out

        def shifts(v, target):
            self.assertEqual(path(v)[16], (target, 6))
            # Each inverse step prescribes the parity on odd denominators.
            rows = [(F(target), 6)]
            for left in reversed(range(16)):
                rows = [(x, j-e) for y, j in rows for e in (0, 1)
                        if 0 <= j-e <= left
                        for x in [(2*y-e)/3**e] if x > 0]
            self.assertEqual(len(rows), 8008)
            return {x-v for x, j in rows}

        a, b = 65604, 66968
        common = shifts(a, 731) & shifts(b, 746)
        self.assertEqual(b-a, 1364)
        self.assertFalse(any(x == y for x, y in zip(path(a), path(b))))
        self.assertEqual(len(common), 935)
        chosen = [F(i, 81) for i in (1216, 1312, 1024)]
        for t in chosen:
            self.assertIn(t, common)
            for v in (a, b):
                first = next(i for i, labels in enumerate(zip(path(v), path(v+t)))
                             if labels[0] == labels[1])
                self.assertEqual(first, 12)
        indices = {int((t % 1)*81) for t in chosen}
        self.assertEqual(indices, {1, 16, 52})
        for d in indices:
            self.assertEqual(Counter(i % 3 for i in range(9*d, 9*d+9)),
                             {0: 3, 1: 3, 2: 3})
        full = Counter(t.denominator for t in common if t.denominator >= 81)
        selected = Counter(t.denominator for t in common if int((t % 1)*81) in indices)
        self.assertEqual(full, {81: 134, 243: 78, 729: 591})
        self.assertEqual(selected, {81: 12, 243: 1, 729: 20})
        price = F(1463, 4000)
        self.assertLess(F(full[81]+full[243], sum(full.values())), price)
        self.assertGreater(F(selected[81]+selected[243], sum(selected.values())), price)

    def test_selected_intercept_coverage(self):
        """Two tested inverse branches from the same full label (29,20,9)."""
        root = set(tr.inverse_starts(29, 20, 9))
        left = set(tr.inverse_starts(27, 20, 8))
        favorable = {x for x in root if x % 3 == 2}
        lags = Counter(y-x for x in favorable for y in favorable if x != y)
        self.assertEqual((len(root), len(favorable), sum(lags.values())),
                         (1265, 421, 176820))
        price = F(7067, 20000)
        covered = set()
        for k, largest, totals, after_deletion in [
            (0, F(74250, 224125), (3060, 48216, 20238, 2478, 11364), 1806),
            (1, F(29160, 83335), (439, 5754, 2514, 279, 1476), 259),
        ]:
            right = set(tr.inverse_starts(27, 20, 8-k))
            for group in (root, left, right):
                self.assertLessEqual(3*sum(x % 3 == 2 for x in group), len(group))

            # All offsets enter the residue means. Only offsets compatible
            # with the specified inverse words enter the separate line test.
            scale = 3**k
            classes = [[0, 0] for _ in range(3*scale)]
            lines = defaultdict(lambda: [0, 0])
            for x, y in product(left, right):
                b = y-scale*x
                i = b % (3*scale)
                classes[i][0] += 1
                classes[i][1] += x % 3 == 2
                if b and i == 2*k:
                    lines[b][0] += 1
                    lines[b][1] += x % 3 == 2
            self.assertEqual(max(F(f, n) for n, f in classes), largest)
            self.assertLess(largest, price)
            good = {b: (n, f) for b, (n, f) in lines.items()
                    if n >= 10 and f > price*n}
            count = sum(n for n, f in good.values())
            hits = sum(f for n, f in good.values())
            source_lags = {(4*b+k)//(3*scale) for b in good}
            lift_count = favorable_lifts = 0
            for x, y in product(left, right):
                b = y-scale*x
                if x % 3 != 2 or b not in good:
                    continue
                # The forward words are 01 on the left and 01 or 11 on the right.
                u = 2*((2*x-1)//3)
                v = (4*y-5)//9 if k else 2*((2*y-1)//3)
                self.assertIn(u, root)
                self.assertIn(v, root)
                self.assertEqual(tr.trajectory(u, 2)[-1], (x, 1))
                self.assertEqual(tr.trajectory(v, 2)[-1], (y, 1+k))
                self.assertEqual((v-u)*3*scale, 4*b+k)
                lift_count += 1
                favorable_lifts += u in favorable and v in favorable
            self.assertEqual(lift_count, hits)
            self.assertEqual(len(source_lags), len(good))
            self.assertTrue(covered.isdisjoint(source_lags))
            covered.update(source_lags)
            self.assertEqual((len(good), count, hits, favorable_lifts,
                              sum(lags[d] for d in source_lags)), totals)
            tests = [tr.profile([n, f], r=1, q=price, prices=[1])
                     for n, f in good.values()]
            self.assertEqual(sum(t["priced_sum"] for t in tests), F(3*hits-count, 2))
            self.assertEqual(sum(t["fixed_min"] for t in tests), after_deletion)
            self.assertEqual(sum(f-1 > price*(n-1) for n, f in good.values()),
                             after_deletion)
        self.assertEqual(sum(lags[d] for d in covered), 12840)

    def test_complete_groups(self):
        data = tr.examples()
        a = data["switch"]
        self.assertEqual(a["counts"], [7, 3, 1])
        self.assertEqual((a["fixed_min"], a["switching_min"]), (1, 0))
        self.assertEqual(sorted(tr.inverse_starts(9, 11, 3)),
                         [196, 197, 198, 200, 202, 204, 205])
        b = data["negative"]
        self.assertEqual(b["counts"], [53, 15, 6, 2, 2])
        self.assertEqual((b["fixed_min"], b["forced_surpluses"]), (2, 2))
        self.assertEqual(b["signed_sum"], F(-1, 2))
        plain = tr.group_profile(17, 11, 5, 4425, 6, prices=[1]*4)
        self.assertEqual(plain["failure_caps"], [286, 95, 31, 10])
        self.assertEqual(plain["possible_range"][1], F(271, 2))
        self.assertEqual(plain["interval_range"][1], F(169, 2))
        self.assertEqual([(x["high_sites"], x["geometric_sum"])
                          for x in data["same_total"]], [(2, 2), (1, 2)])

    def test_all_subsets(self):
        # Four rivals. Compute each deletion without using the recurrence.
        for a in range(1, 6):
            for depths in combinations_with_replacement(range(a+1), 4):
                n = [1+sum(d >= j for d in depths) for j in range(a+1)]
                for q in [tr.Q, F(2, 5)]:
                    cases = []
                    for mask in product((0, 1), repeat=4):
                        left = [d for d, drop in zip(depths, mask) if not drop]
                        m = [1+sum(d >= j for d in left) for j in range(a+1)]
                        sites = [int(v > q*u) for u, v in zip(m, m[1:])]
                        cases.append((sum(mask), sites, [x-y for x, y in zip(n, m)]))
                    for r in range(6):
                        result = tr.profile(n, r, q)
                        rows = [(s, d) for cost, s, d in cases if cost <= r]
                        best = min(sum(s) for s, _ in rows)
                        self.assertEqual(result["fixed_min"], best)
                        self.assertIn(result["removed_counts"],
                                      [d for s, d in rows if sum(s) == best])
                        self.assertEqual(result["switching_min"],
                                         sum(min(s[j] for s, _ in rows) for j in range(a)))
                        self.assertLessEqual(result["forced_surpluses"],
                                             result["actual_surpluses"])

    def test_deepest_deletions(self):
        checked = 0
        for a in range(1, 9):
            for d in combinations_with_replacement(range(a+1), 7):
                n = [1+sum(t >= j for t in d) for j in range(a+1)]
                for r in range(1, 8):
                    left = [1+sum(t >= j for t in d[:-r]) for j in range(a+1)]
                    self.assertEqual(left, [max(1, u-r) for u in n])
                    for j in range(a):
                        if 5000*left[j+1] > 1761*left[j]:
                            self.assertTrue(5000*n[j+1]-1761*n[j] > 3239*r or
                                            (n[j+1] <= r and n[j] <= r+2))
                    checked += 1
        self.assertEqual(checked, 90083)

    def test_price_range_is_sharp(self):
        for a in range(1, 5):
            for w in product((0, 1, 3), repeat=a):
                values = []
                for middle in combinations_with_replacement(range(2, 7), a-1):
                    n = [6, *reversed(middle), 2]
                    values.append(sum(F(p*(3*v-u), 2) for p, u, v in zip(w, n, n[1:])))
                bounds = tr.profile(n, prices=w)["possible_range"]
                self.assertEqual(bounds, [min(values), max(values)])

    def test_interval_enumeration(self):
        for lo, width in product(range(1, 8), range(1, 8)):
            hi = lo+width
            for y in range(lo, hi+1):
                rivals = [x for x in range(lo, hi+1) if x != y]
                caps = tr.interval_caps(lo, hi, y, 3)
                cases = {}
                for mask in product((0, 1), repeat=width):
                    n = [1+sum((v-y) % 3**j == 0 for v, b in zip(rivals, mask) if b)
                         for j in range(4)]
                    value = sum(F(p*(3*v-u), 2) for p, u, v in zip((2, 1, 5), n, n[1:]))
                    cases.setdefault((n[0], n[3]), []).append(value)
                for (total, end), values in cases.items():
                    bound = tr.price_range([total, total, end, end], [F(2), F(1), F(5)], caps)
                    self.assertEqual(bound, [min(values), max(values)])

    def test_overlap_and_price_breakpoints(self):
        for a, b, c, d in product(range(4), repeat=4):
            rows = [(2, a, b), (3, c, d)]
            data = tr.match(rows)
            self.assertEqual(data, tr.match([(2, a, 0), (2, 0, b), (3, c, d)]))
            def upper(s):
                return (s*(b-F(d, 2)) + max(a-s*b, (s*b-a)/2)
                        + max(c-s*d, (s*d-c)/2))
            optimum = min(upper(F(i, j)) for i in range(4) for j in range(1, 4))
            self.assertEqual(data["best"]["upper"], optimum)
            self.assertGreaterEqual(optimum, data["target_signed"])
            self.assertEqual(upper(data["best_scale"]), optimum)
        sharp = tr.match([(2, 2, 1), (3, 1, 2)])
        self.assertEqual(sharp["unit"]["upper"], sharp["target_signed"])

    def test_common_mass_and_witness(self):
        for i in range(21):
            theta = 1+F(i, 20)
            case = tr.example_cover(theta)
            self.assertTrue(case["optimal"])
            self.assertEqual(case["outside_lower"], F(1, 5)+theta*F(7, 20))
        exact = F(54251, 52500)
        self.assertEqual(tr.example_cover(exact)["signed_upper"], tr.TARGET)
        self.assertEqual(tr.example_cover(exact-F(1, 10**12))["comparison"],
                         "insufficient_constraints")
        twice = tr.cover([(3, 1)], [("a", 3, 1), ("b", 3, 1)], [("a", 1, 1), ("b", 1, 1)])
        self.assertEqual((twice["reward"], twice["excess"], twice["outside_lower"]), (2, 1, 1))
        self.assertEqual(tr.cover([(3, 1)], [("a", 3, 1)], [("a", 1, 0)])["comparison"],
                         "unresolved")
        for extra in [[(2, 1)], [(2, 0), (3, 0)], [(2, 2), (3, 1)], [(2, 1), (2, 0)]]:
            with self.assertRaises(ValueError):
                tr.cover([(2, 1)], [("a", 3, 1)], [("a", 1, 1)], extra)
        with self.assertRaises(ValueError):
            tr.cover([(2, 1)], [("a", 2, 1)], [("a", 1, 1)])

    def test_exact_boundary(self):
        a = tr.shifted_test(62, 31, 3)
        self.assertTrue(a["survives"])
        self.assertEqual((a["inner"], a["outer"], a["average"]),
                         (F(11, 26), F(1, 2), F(12, 13)))
        self.assertEqual((a["boundary_ratio"], a["leaf_ratio"]), (0, F(1, 9)))
        b = tr.shifted_test(14, 81, 5)
        self.assertFalse(b["survives"])
        self.assertEqual(b["boundary_ratio"], F(20, 1863))
        self.assertEqual(b["average"], F(899, 6256))
        for t, x in [(7, 27), (9, 41), (12, 51), (20, 65), (72, 199)]:
            for h in range(1, 7):
                row = tr.shifted_test(t, x, h)
                self.assertEqual(row["weight"], tr.tree_bound(h)["weight"])
                self.assertEqual(row["average"], row["inner"]+row["outer"])
                self.assertGreaterEqual(row["boundary_ratio"], 0)

    def test_certificate(self):
        bounds = tr.tree_bound()
        self.assertLess(bounds["weight"], F("2.071082"))
        self.assertLess(bounds["leaf_upper"], F(".782544"))
        self.assertGreater(3*(1-F(".782544"))/(2*F("2.071082")), tr.TARGET)
        self.assertEqual(tr.descent_check(), 183)
        # Independently sum over words for small stopping depths.
        for depth in range(1, 9):
            stack = [(0, 0)]
            total = leaf = F(0)
            while stack:
                h, p = stack.pop()
                if h == depth or 3**p < 2**h:
                    leaf += F(1, 2**h)*(1+F(h, 3*2**20))**2*F(
                        tr.isqrt(3**p*10**34//2**h), 10**17)
                else:
                    total += F(1, 3**p)
                    stack.extend([(h+1, p), (h+1, p+1)])
            bound = tr.tree_bound(depth)
            self.assertEqual(total, bound["weight"])
            self.assertTrue(0 < bound["leaf_upper"]-leaf < F(2, 10**17))

    def test_invalid(self):
        for n in [[], [2], [2, 0], [1, 2]]:
            with self.assertRaises(ValueError):
                tr.profile(n)
        for opt in [dict(r=-1), dict(q=F(1, 3)), dict(q=F(1, 2)),
                    dict(prices=[1, 2]), dict(prices=[-1])]:
            with self.assertRaises(ValueError):
                tr.profile([4, 2], **opt)
        with self.assertRaises(ValueError):
            tr.group_profile(9, 11, 3, 181, 3)
        with self.assertRaises(ValueError):
            tr.match([(3, 0, -1)])


if __name__ == "__main__":
    unittest.main()
