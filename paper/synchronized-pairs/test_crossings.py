"""Finite replays for the bounds on crossings and supplying labels."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

import crossings as cr
from dyadic import STRICT, WEAK, list_cost
from test_dyadic import first_entry, inverses, runs, singleton
from verify import advance, label, peak, row_norm


def trajectory(x, steps):
    out = [x]
    for _ in range(steps):
        out.append(advance(out[-1]))
    return out


def original_list(x, t, cutoff):
    """Return the unthinned list and minimum favorable share from odd two."""
    z, b = label(x, t)
    y = advance(x)
    assert x % 2 and x <= cutoff and z > 2
    full = sorted(v for v in inverses(z, t-1, b-1) if v <= (3*cutoff+1)//2)
    assert y in full and singleton(runs(y, t-1))
    odd = 0
    share = F(1)
    v = y
    for j in range(1, max(full).bit_length()+1):
        odd += v % 2
        v = advance(v)
        if odd >= 2:
            cell = [u for u in full if (u-y) % 2**j == 0]
            share = min(share, F(sum(u % 3 == 2 for u in cell), len(cell)))
    # Every later cell is a singleton.
    return full, share


class CrossingTests(TestCase):
    def test_constants(self):
        self.assertLess(cr.check_constants(), F('.0441'))
        self.assertEqual(len(list(cr.rows())), 5)
        cr.check_exponents()
        self.assertGreater(cr.check_delays(), F('.00046154'))

    def test_quota_charge(self):
        self.assertEqual(len(list(cr.quota_rows())), 2)
        for q in (STRICT, WEAK):
            for e, r, lost, g, others in product(range(6), repeat=5):
                n = r+lost+g
                k = e+n
                value = max(n+others if n else 0, 2*r+list_cost(q, lost)+g)
                take = (g >= 1 and others <= 1) or (g >= 2 and others == 2)
                bonus = ((k == 1)+2*(k == 2)) if e == 0 else 0
                rhs = 55*(2*e*e+45*e) + 235*(4*r*r+value**2+bonus+20*take)
                self.assertGreaterEqual(rhs, 235*9*k)

    def test_quota_on_first_entry_groups(self):
        # Ordinary cycle, fixed cutoffs. This checks only the group rule.
        cutoff = 500
        ylimit = (3*cutoff+1)//2
        zlimit = 501*ylimit//500
        groups = defaultdict(list)
        for y in range(1, zlimit+1):
            groups[first_entry(y)].append(y)
        sources = set()
        seen = set()
        for (_, entry, _), group in groups.items():
            full = [y for y in group if y <= ylimit]
            favorable = {y for y in full if y % 3 == 2}
            if not favorable:
                continue
            src = {first_entry((2*y-1)//3) for y in favorable}
            self.assertEqual(len(src), 1)
            self.assertTrue(src.isdisjoint(sources))
            sources.update(src)
            weights = {y: F(int(y in favorable)) for y in group}
            states = {y: (y, 0) for y in group}
            for _ in range(entry):
                cells = defaultdict(list)
                for y, (v, b) in states.items():
                    states[y] = advance(v), b+v % 2
                    cells[states[y]].append(y)
                for cell in cells.values():
                    good = sum(y in favorable for y in cell)
                    quota = F(max(0, 50*good-17*len(cell)), 33)
                    old = sum(weights[y] for y in cell)
                    self.assertLessEqual(quota, old)
                    if old:
                        for y in cell:
                            weights[y] *= quota/old
            self.assertEqual(len(set(states.values())), 1)
            others = len(group)-len(favorable)
            self.assertEqual(sum(weights.values()),
                             max(0, len(favorable)-F(17*others, 33)))
            for q in (STRICT, WEAK):
                chosen = set()
                for y in favorable:
                    if not singleton(runs(y, max(0, entry-1))):
                        continue
                    share = F(1)
                    v, b = y, 0
                    for j in range(1, ylimit.bit_length()+1):
                        b += v % 2
                        v = advance(v)
                        if b >= 2:
                            cell = [w for w in full if (w-y) % 2**j == 0]
                            share = min(share, F(sum(w in favorable for w in cell), len(cell)))
                    if (share > q if q == STRICT else share >= q):
                        chosen.add(y)
                value = sum(weights[y] for y in chosen)
                lower = max(0, len(chosen)-F(17*others, 33))
                self.assertGreaterEqual(value, lower)
                if (chosen and others <= 1) or (len(chosen) >= 2 and others == 2):
                    seen.add(q)
                    self.assertGreaterEqual(value, F(16, 33))
        self.assertEqual(seen, {STRICT, WEAK})

    def test_delayed_pairs_on_the_original_list(self):
        # The example through 945 is off the peak. Retain every denominator.
        ys = [x for x in range(1, 946) if label(x, 19) == (20, 9)]
        self.assertEqual(len(ys), 12)
        delayed = []
        for n in range(20):
            finer = Counter(label(x, n) for x in ys)
            loss = len(ys)**2 - row_norm(finer)
            direct = sum(label(x, n) != label(y, n) for x in ys for y in ys)
            self.assertEqual(loss, direct)
            delayed.append(loss)
        self.assertEqual(delayed[14:], [92, 42, 22, 22, 22, 0])
        self.assertTrue(all(a >= b for a, b in zip(delayed, delayed[1:])))

    def test_integer_charges(self):
        for test in (STRICT, WEAK):
            for e, r, j, failed, good in product(range(6), repeat=5):
                k = e+r+j+failed+good
                d = 2*r+j+list_cost(test, failed)+good
                self.assertLessEqual(4*k*k+41*k, 53*e*e+25*r*r+40*j*j
                                     + 5*d*d+740*(good > 0))
                if j:
                    continue
                for a, tau, cost, _, _ in cr.COMPONENT:
                    b = 10-a
                    price = tau*((a+F(1, 8))*e*e + b*e) + 5*r*r + d*d
                    price += (k == 1 and not e) + cost*(good > 0)
                    self.assertLessEqual(a*k*k+b*k, price)

    def test_telescoping_and_first_crossing(self):
        for x in range(1, 400, 2):
            path = trajectory(x, 80)
            total = correction = F(0)
            b = 0
            for i, v in enumerate(path):
                q = F(2**i, 3**b)
                self.assertEqual(q*v, x+correction)
                self.assertEqual(total, 4*correction+q-1)
                total += q
                if v % 2:
                    correction += q/3
                    b += 1
            for after_entry in (False, True):
                b = 0
                stop = None
                for i, v in enumerate(path[1:], 1):
                    b += path[i-1] % 2
                    budget = 2**3 * cr.schedule(b) * (i+1 if after_entry else 1)
                    if stop is None and 8**i >= 27**b*budget:
                        self.assertEqual(path[i-1] % 2, 0)
                        prev = budget*i//(i+1) if after_entry else budget
                        self.assertLess(8**(i-1), 27**b*prev)
                        stop = i
                    if v**3*budget <= x**3:
                        self.assertIsNotNone(stop)
                        self.assertEqual(len(set(path[:i])), i)
                        break

    def test_after_cycle_entry(self):
        # A fixed clock alone need not recover the first-entry label.
        self.assertEqual([label(x, 8) for x in (13, 17)], [(2, 3)]*2)
        self.assertEqual([first_entry(x) for x in (13, 17)],
                         [(2, 6, 2), (2, 8, 3)])
        for i in range(17):
            pre, all_times = defaultdict(set), defaultdict(set)
            for x in range(1, 501, 2):
                v, b = label(x, i)
                key = first_entry(v), b
                source = first_entry(x)
                all_times[key].add(source)
                if i <= source[1]:
                    pre[key].add(source)
            self.assertTrue(all(len(s) <= 1 for s in pre.values()))
            self.assertTrue(all(len(s) <= i+1 for s in all_times.values()))

    def test_fixed_clock_collision(self):
        for lift in (0, 2**80):
            offset = 2**77*lift
            cutoff = offset+500
            lower = cutoff//50 if lift else 16
            image = 3*2**76*lift
            expected = [684, 685, 686, 689, 690, 691, 694, 695, 697, 706, 707]
            for r, share in zip([457, 459, 463, 471], [F(1, 2), F(1, 2), F(2, 3), F(1, 2)]):
                x = offset+r
                path = trajectory(x, 77)
                self.assertGreater(min(path[:-1]), lower)
                self.assertLessEqual(path[-1], lower)
                self.assertEqual(label(x, 77), (10+3**45*lift, 45))
                if lift:
                    self.assertGreater(min(path), 2**71)
                full, minimum = original_list(x, 77, cutoff)
                self.assertEqual([v-image for v in full], expected)
                self.assertEqual(minimum, share)
                self.assertTrue(minimum > STRICT and minimum >= WEAK)

    def test_different_clocks_same_landing(self):
        for lift in (0, 2**80):
            cutoff = 100+2**55*3*lift
            labels = set()
            for r, h, b, size in [(63, 56, 35, 2), (71, 53, 33, 1),
                                  (91, 47, 29, 1), (95, 55, 34, 2)]:
                x = r+2**h*3**(35-b)*lift
                path = trajectory(x, 56)
                self.assertGreater(min(path[:h]), cutoff//2)
                self.assertLessEqual(path[h], cutoff//2)
                self.assertEqual(label(x, h), (46+3**35*lift, b))
                if lift:
                    self.assertGreater(min(path), 2**71)
                z, odds = label(x, 56)
                labels.add((z, odds))
                self.assertEqual(sum(v <= cutoff for v in inverses(z, 56, odds)), size)
                _, minimum = original_list(x, 56, cutoff)
                self.assertTrue(minimum > STRICT and minimum >= WEAK)
            self.assertEqual(len(labels), 4)

    def test_finite_peaks(self):
        # At these actual maxima check both the original and extended groups.
        for t, start, n in [(14, 81, 4), (20, 63, 8)]:
            x, c, _ = peak(t, start)
            self.assertEqual(x, start)
            full, alive, extended = Counter(), Counter(), Counter()
            targets = defaultdict(set)
            for u in range(1, x+1):
                src = label(u, t)
                if src[0] <= 2:
                    continue
                full[src] += 1
                dest = label(u, t+n)
                if dest[0] > 2:
                    alive[src] += 1
                    extended[dest] += 1
                    for i in range(1, n+1):
                        v, b = label(u, i)
                        self.assertGreater(label(v, t)[0], 2)
                        targets[i, b, label(v, t)].add(dest)
            self.assertEqual(row_norm(full), c)
            self.assertGreater(c, row_norm(alive))
            self.assertLessEqual(2*(len(alive)-len(extended)),
                                 row_norm(extended)-row_norm(alive))
            self.assertTrue(all(len(s) == 1 for s in targets.values()))

    def test_parity_filter(self):
        for ell, threshold, expected in [(4, 2, 12), (8, 2, 216), (10, 3, 891)]:
            kept = {w for w in product((0, 1), repeat=ell) if cr.keep(w, threshold)}
            self.assertEqual(len(kept), expected)
            for base, stride in [(1, 1), (2**71+121, 3)]:
                actual = Counter()
                for j in range(2**ell):
                    x = base+j*stride
                    bits = tuple(v % 2 for v in trajectory(x, ell)[:-1])
                    if bits in kept:
                        actual[bits] += 1
                self.assertEqual(actual, Counter(kept))
