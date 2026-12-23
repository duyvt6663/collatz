"""Independent finite tests of the full paper's joint comparisons."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import unittest

import certify
import framework
import gaps
from pairs import Population
from test_preprint import forward


class JointComparisonTests(unittest.TestCase):
    def test_weighted_pair_count(self):
        for t, x in [(10, 15), (14, 81), (17, 67), (23, 199), (28, 112),
                     (32, 198), (38, 315), (72, 199)]:
            for q in (certify.P, certify.Q34):
                r = framework.joint(t, x, q)
                case = certify.sample(t, x, q)
                selected = {v for row in case['labels'] for v in row['passing']}
                pop = Population(t, r['Y'], r['Z'])
                total = diag = F(0)
                for a, b in product(selected, repeat=2):
                    z, first = forward(a, t)
                    v, second = forward(b, t)
                    if z == v and z > 2 and first.count('O') == second.count('O'):
                        total += pop.f[a]*pop.f[b]
                        if a == b:
                            diag += pop.f[a]**2
                self.assertEqual((r['diagonal'], r['paired']), (diag, total))
                self.assertEqual(r['m'], case['totals']['m'])
                self.assertEqual(r['support'], case['totals']['support'])
                self.assertLessEqual(r['grouped'], r['tree_grouped'])
                self.assertLessEqual(r['tree_grouped'], total)
                self.assertLessEqual(total, r['restricted_upper'])
                self.assertLessEqual(r['restricted_upper'], r['original_upper'])

    def test_agreement_with_twelve_word_program(self):
        for t, x in [(14, 81), (17, 67), (23, 199), (38, 4882), (72, 199)]:
            broad = framework.joint(t, x, certify.Q34, True)
            small = certify.sample(t, x, certify.Q34)
            existing = gaps.sample(t, x)
            self.assertEqual(broad['m'], existing['common_pairs'])
            self.assertEqual(broad['support'], existing['actual_support'])
            retained = {v['label']: set(v['retained']) for v in existing['labels']}
            four = {v['label']: set(v['passing']) for v in small['labels']}
            for tag, _, _, members, *_ in broad['rows']:
                self.assertEqual(set(members), retained[tag])
                self.assertLessEqual(four[tag], retained[tag])
                for y in retained[tag]-four[tag]:
                    word = forward(y, t-1)[1]
                    e = [len(part) for part in word.split('O')]
                    self.assertEqual(e[0]//2+e[1]//2, 1)
            if t == 38:
                self.assertEqual(retained[62, 20], {7205, 7292})
                self.assertFalse(four[62, 20])

    def test_exact_quota_capacity_on_two_leaves(self):
        pop = Population(17, 101, 101)
        # Quotas are integer multiples of 1/33. Enumerate all leaf allocations
        # on that grid. Tree integrality makes this the real optimum as well.
        for a, b in [(86, 89), (98, 101), (65, 86), (14, 65)]:
            inequalities = set()
            for groups in pop.groups:
                for row in groups.values():
                    if a in row or b in row:
                        num = max(0, 50*len(set(row) & pop.good)-17*len(row))
                        inequalities.add((a in row, b in row, num))
            best = max(i+j for i, j in product(range(34), repeat=2)
                       if all(u*i+v*j <= w for u, v, w in inequalities))
            self.assertEqual(framework.subtree_cap(pop, {a, b}), F(best, 33))

    def test_joint_equality_and_strict_improvement(self):
        p = framework.joint(17, 67)
        self.assertEqual(p['original_upper']-p['restricted_upper'], F(32, 33))
        self.assertEqual(p['grouped'], p['restricted_upper'])
        q = framework.joint(72, 199)
        self.assertEqual(q['tree_grouped']/q['grouped'], F(256, 25))
        self.assertEqual(q['tree_distinct'], F(10, 11))
        self.assertEqual(q['tree_grouped'], q['restricted_upper'])

    def test_common_time_mergers_and_exceptions(self):
        z = framework.inner(28, 501)
        self.assertEqual((z['edges'], z['targets']), (60, 59))
        self.assertEqual([z[k] for k in ('C', 'full', 'arrivals', 'correction', 'head_square')],
                         [760, 748, 49, 49, 104])
        self.assertGreater(z['full']-z['arrivals'], z['C']-z['head_square'])
        # Recount from forward words. Check the correction for each member,
        # including those other than the largest in an exceptional list.
        for t, x in [(10, 24), (10, 199), (17, 67), (28, 501), (72, 199)]:
            parents, images = defaultdict(list), defaultdict(list)
            for y in range(1, x+1):
                z, word = forward(y, t)
                if z > 2:
                    parents[z, word.count('O')].append(y)
                z, word = forward(y, t-1)
                images[z, 1+word.count('O')].append(y)
            for r in [F(103, 150), F(3, 4), F(9, 10)]:
                p = framework.inner(t, x, r)
                exceptional = arrivals = 0
                for label in parents:
                    vs = images[label]
                    if not vs:
                        continue
                    if forward(label[0], 1)[0] <= 2:
                        arrivals += len(vs)**2
                    elif max(parents[label]) > r*max(vs):
                        exceptional += len(vs)**2
                        for v in vs:
                            k, charge = v, F(1)
                            for _ in range(t-1):
                                if k % 2:
                                    charge *= 1+F(1, 3*k)
                                k = forward(k, 1)[0]
                            self.assertGreater(charge, 3*r/2)
                self.assertEqual((arrivals, exceptional), (p['arrivals'], p['correction']))

    def test_earlier_cutoffs_of_certified_maxima(self):
        for t, trial in [(10, 15), (14, 81), (17, 67), (72, 199)]:
            X, C, _ = certify.peak(t, trial)
            for v in range(1, X+1):
                data = framework.inner(t, v)
                D = C*F(v, X)**3
                # For r = 103/150 use a rational lower bound on alpha_r.
                self.assertGreaterEqual(data['heads']*D, F('.274')*data['N']**2)
                self.assertGreaterEqual(data['head_square'], data['heads'])


if __name__ == '__main__':
    unittest.main()
