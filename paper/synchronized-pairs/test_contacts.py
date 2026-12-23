"""Independent checks of the finite bounds on the selected square."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

import contacts as ct
from test_dyadic import first_entry, inverses, runs, singleton
from verify import advance, label


def passes(y, known, q):
    for j in range(1, max(known).bit_length()+1):
        if label(y, j)[1] < 2:
            continue
        cell = [v for v in known if (v-y) % 2**j == 0]
        share = F(sum(v%3 == 2 for v in cell), len(cell))
        if share < q or (q == ct.STRICT and share == q):
            return False
    return True


def exhaustive(known, prizes, pool, q):
    """Try every common choice of extra members in the same list."""
    best = -1
    out = {}
    for n in range(len(pool)+1):
        score = max(sum(w for y, w in prizes.items()
                        if passes(y, known+list(added), q))
                    for added in combinations(pool, n))
        if score > best:
            out[n] = score
            best = score
    return out


def height_to_cycle(x, L):
    # Exactly two more distinct inputs after first entry.
    for t in range(1, first_entry(x)[1]+3):
        b = label(x, t)[1]
        k = b.bit_length()-1
        budget = (t+1)*2**k*(k+1)*(k+2)
        if F(2**t, 3**b*L)**3 >= budget:
            return False
    return True


def ordinary(X, L, q):
    """Calculate the limit directly by first entry, with full denominators."""
    C = sum(n*n for n in Counter(first_entry(x) for x in range(1, X+1)).values())
    Y = (3*X+1)//2
    groups = defaultdict(list)
    for y in range(1, 501*Y//500+1):
        groups[first_entry(y)].append(y)
    pairs = F(0)
    for (_, entry, _), group in groups.items():
        known = [y for y in group if y <= Y]
        favorable = {y for y in known if y%3 == 2}
        if not favorable:
            continue
        weight = {y: F(int(y in favorable)) for y in group}
        for j in range(1, entry+1):
            cells = defaultdict(list)
            for y in group:
                cells[label(y, j)].append(y)
            for cell in cells.values():
                old = sum(weight[y] for y in cell)
                f = len(favorable.intersection(cell))
                new = max(0, F(50*f-17*len(cell), 33))
                assert old >= new
                if old:
                    for y in cell:
                        weight[y] *= new/old
        pairs += sum(weight[y] for y in favorable
                     if singleton(runs(y, max(0, entry-1)))
                     and passes(y, known, q)
                     and height_to_cycle((2*y-1)//3, L))**2
    return C, pairs


class ContactTests(TestCase):
    def test_local_inverse_search(self):
        for X in range(2, 90):
            Z = ct.cutoffs(X)[1]
            for H in (1, 2, 4, 5, 7, 9, 11, 14):
                piece = next(p for p in ct.observe(Z, H) if X in p.vertices)
                self.assertEqual(ct.mandatory(X, Z, H), piece)
        with self.assertRaises(OverflowError):
            ct.mandatory(2, 75, 3, max_nodes=1)
        with self.assertRaises(ValueError):
            ct.mandatory(2, 75, 3, floor=2)

    def test_entry_partition(self):
        for H in (1, 3, 5, 10, 30):
            for part in ct.observe(120, H):
                actual = part.vertices.intersection({1, 2})
                self.assertIn(actual, ct.paths(part, False))
                guess = ct.project(part, actual)
                key, reverse = {}, {}
                for x in part.vertices:
                    truth = first_entry(x)
                    self.assertEqual(key.setdefault(guess[x], truth), truth)
                    self.assertEqual(reverse.setdefault(truth, guess[x]), guess[x])
                if part.cycle:
                    self.assertFalse(list(ct.paths(part, True)))
                else:
                    self.assertEqual(list(ct.paths(part, True)), [frozenset()])

    def test_five_step_paths(self):
        # Both favorable images can be on the proposed cycle separately.
        # Their paths into z start on opposite sides in reverse.
        lift = 2**80
        z = 2+3**6*lift
        Z = ct.cutoffs(8*z)[1]
        leaves = {}
        vertices = {z}
        for j in range(6):
            ys = {y+32*3**(6-j)*lift: y for y in inverses(2, 5, j)}
            self.assertEqual(set(ys), set(inverses(z, 5, j)))
            for x, y in ys.items():
                if x <= Z:
                    leaves[y] = x
                for _ in range(5):
                    vertices.add(x)
                    x = advance(x)
                self.assertEqual(x, z)
        self.assertEqual(set(leaves), {1, 4, 5, 6, 16, 20, 21})
        good = {i for i, y in leaves.items() if ct.favorable(y, 12*z)}
        self.assertEqual(good, {5, 20})
        part = ct.Piece(frozenset(vertices), z, frozenset())
        feasible = set()
        for path in ct.paths(part, False):
            lab = ct.project(part, path)
            allowed = frozenset(i for i in good
                                if ct.gap(leaves[i], lab[leaves[i]][1]-bool(path), False))
            feasible.add(allowed)
        self.assertEqual(feasible, {frozenset(), frozenset({5}), frozenset({20})})

    def test_original_test_lengths(self):
        for x in range(1, 100):
            for t in range(24):
                g = runs(x, t)
                self.assertEqual(ct.gap(x, t, False), singleton(g))
                self.assertEqual(ct.gap(x, t, True), singleton(g) and g[0] < 2)
            if x%2:
                for L in (2, 8, 16):
                    self.assertEqual(ct.height(x, 150, L, False), height_to_cycle(x, L))

    def test_missing_positions(self):
        Y = 122
        known = {x for x in range(1, Y+1) if x%7 in (1, 3, 6)}
        outside = [x for x in range(1, Y+1) if x%3 == 2 and x not in known]
        bound = ct.outside_slots(Y, known)
        for j in range(9):
            for r in range(2**j):
                self.assertEqual(bound(r, j), sum(x%2**j == r for x in outside))

    def test_joint_frequency_repairs(self):
        known = [465, 473, 513, 471, 479, 519]
        prizes = {473: F(3, 5), 479: F(4, 5)}
        for q in (ct.STRICT, ct.WEAK):
            out = ct.repair(known, prizes, [497, 503], q)
            self.assertEqual(out, {0: 0, 1: F(4, 5), 2: F(7, 5)})
            for pool in ([], [497], [497, 503], [497, 503, 527, 593, 551]):
                self.assertEqual(ct.repair(known, prizes, pool, q),
                                 exhaustive(known, prizes, pool, q))
            for f, u in ((3, 5), (17, 33), (8, 19), (1, 6)):
                y = list(range(3, 460, 4))
                good = [v for v in y if v%3 == 2]
                group = good[:f]+[v for v in y if v%3 != 2][:u]
                scores = {v: F(1, i+1) for i, v in enumerate(good[:f])}
                extra = good[f:f+4]
                self.assertEqual(ct.repair(group, scores, extra, q),
                                 exhaustive(group, scores, extra, q))

    def test_square_budget(self):
        rows = [ct.Row(2, 1, 2, {0: 0, 1: F(1, 3), 3: 1}),
                ct.Row(1, 0, 0, {0: 0}),
                ct.Row(3, 3, 1, {0: F(2, 3), 2: F(5, 2)})]
        for C in range(12, 42):
            costs = []
            for added in product(range(6), repeat=3):
                used = sum((r.s+v)**2 for r, v in zip(rows, added))
                if used <= C:
                    passing = sum(min(r.passing(v)+v, ct.quota(r.f+v, r.u))**2
                                  for r, v in zip(rows, added))
                    costs.append(used-passing)
            self.assertEqual(ct.root_cost(rows, C), min(costs, default=None))
        self.assertIsNone(ct.cross_cost(rows, 15))  # no single oriented pair
        self.assertIsNone(ct.cross_cost(rows, 13))

    def test_monotone_bounds_and_limit(self):
        for q, L in product((ct.STRICT, ct.WEAK), (8, 16)):
            for X in (2, 4, 7, 11, 14, 17):
                C, truth = ordinary(X, L, q)
                for upper in (ct.joint_upper, ct.root_upper, ct.partition_upper):
                    old = C
                    for H in (1, 3, 5, 9, 15, 40, 80):
                        result = upper(X, C, H, L, q)
                        self.assertLessEqual(truth, result)
                        self.assertLessEqual(result, old)
                        old = result
                    self.assertEqual(old, truth)
            for X in (30, 75, 128):
                C, truth = ordinary(X, L, q)
                self.assertEqual(ct.root_upper(X, C, 200, L, q), truth)

    def test_complementary_upper_bounds(self):
        self.assertEqual(ordinary(14, 8, ct.STRICT), (16, F(5701, 1089)))
        self.assertEqual(ordinary(17, 8, ct.STRICT), (21, F(5957, 1089)))
        self.assertLess(ct.joint_upper(14, 16, 1), ct.root_upper(14, 16, 1))
        self.assertLess(ct.root_upper(17, 21, 5), ct.joint_upper(17, 21, 5))
        for bound in (ct.joint_upper, ct.root_upper):
            self.assertIsNone(bound(14, 15, 80))
            self.assertGreaterEqual(bound(14, 16, 80, proportional=False),
                                    bound(14, 16, 80))

    def test_high_start_observed_piece(self):
        x = 2**71+14*2**38-1
        part = ct.mandatory(x, ct.cutoffs(x)[1], 37, floor=2**71)
        self.assertEqual(len(part.vertices), 39)
        self.assertEqual(part.root, label(x, 38)[0])
        for q, L, escape in product((ct.STRICT, ct.WEAK), (8, 16), (False, True)):
            self.assertEqual(ct.root_upper(x, 1, 37, L, q, escape), 1)

    def test_common_partition_and_known_mergers(self):
        for X, C, H, result in ((14, 16, 1, 6), (14, 16, 6, F(5701, 1089)),
                                (17, 21, 5, F(5957, 1089)), (27, 39, 3, F(2797, 363))):
            self.assertEqual(ct.partition_upper(X, C, H), result)
            self.assertLessEqual(result, min(ct.joint_upper(X, C, H),
                                             ct.root_upper(X, C, H)))
        self.assertIsNone(ct.partition_upper(14, 15, 80))
        fixed = (2, 24, 11)
        self.assertEqual([x for x in range(1, 158) if first_entry(x) == fixed],
                         [153, 156, 157])
        group = [x for x in range(1, 237) if first_entry(x) == (2, 23, 10)]
        self.assertEqual(group, [228, 229, 230, 236])
        self.assertTrue(height_to_cycle(153, 16))
        for x, y, date, state in ((228, 229, 3, (86, 1)), (228, 230, 5, (65, 2)),
                                  (230, 236, 14, (11, 6)), (14, 15, 6, (20, 4))):
            self.assertEqual(next(t for t in range(25) if label(x, t) == label(y, t)),
                             date)
            self.assertEqual(label(y, date), state)
        piece = ct.mandatory(157, 236, 2)
        rows = ct.fragments(piece, piece.cycle, 157, 2, 16, False)[1]
        row = next(r for r in rows if 230 in r.group)
        self.assertEqual(sorted(row.group), group)
        self.assertEqual(row.eligible, (230,))
        self.assertEqual(ct.weights(group, 236, 2)[230], 1)
        final = ct.weights(group, 236, 23)
        self.assertEqual(final[230], 0)
        self.assertEqual(final[236], F(32, 33))
        for q in (ct.STRICT, ct.WEAK):
            self.assertTrue(passes(230, group, q))
            self.assertEqual(ct.class_weight([row], 236, 2, q), 0)

    def test_all_tree_extensions(self):
        # Compare the recursion with all 105 full binary trees on five
        # distinguishable leaves. Leaves 0 and 1 must join before 2 in
        # the restriction to {0,1,2}. The second fragment is {3,4}.
        def all_trees(leaves):
            if len(leaves) == 1:
                yield leaves[0]
                return
            for n in range(len(leaves)-1):
                for other in combinations(leaves[1:], n):
                    left = (leaves[0],)+other
                    right = tuple(i for i in leaves if i not in left)
                    yield from product(all_trees(left), all_trees(right))

        def evaluate(tree, net, marked):
            if isinstance(tree, int):
                return {tree}, net[tree], F(int(tree in marked)), True
            a, u, x, ok = evaluate(tree[0], net, marked)
            b, v, y, other = evaluate(tree[1], net, marked)
            group = a|b
            valid = ok and other and not (2 in group and ((0 in group) != (1 in group)))
            scale = F(max(0, u+v), max(1, max(0, u)+max(0, v)))
            return group, u+v, (x+y)*scale, valid

        trees = list(all_trees(tuple(range(5))))
        self.assertEqual(len(trees), 105)
        for net in ((33, -17, -17, 33, -17), (33, 33, -17, 33, -17),
                    (33, 33, -17, -17, 33)):
            for marked in ({0}, {3} if net[3] > 0 else {4}, {0, 1} if net[1] > 0 else {0, 3}):
                values = [evaluate(t, net, marked) for t in trees]
                exact = max(w for _, _, w, ok in values if ok)

                def build(t):
                    children = () if isinstance(t, int) else tuple(map(build, t))
                    _, amount, value, _ = evaluate(t, net, marked)
                    return ct.Tree(amount, value, children)

                self.assertEqual(ct.common_tree([build(((0, 1), 2)), build((3, 4))]), exact)

    def test_signed_comparison(self):
        for b in (-4, -1, 0, 1, 4):
            for d in range(-12, 13):
                src, dst = (2, 20+d, 5+b), (2, 20, 5)
                if b:
                    k = abs(b).bit_length()-1
                    w = 2**k*(k+1)*(k+2)
                    truth = (F(2)**d/F(3)**b)**3 >= 7**3*w
                else:
                    truth = d >= 3
                self.assertEqual(ct.visible(src, [dst], 3, 7), truth)
                self.assertFalse(ct.visible(src, [(1, 20, 5)], 3, 7))
        for D, A, cap in ((4, 16, '.000621'), (6, 64, '.00000971')):
            self.assertLess(ct.signed_cost(D, A), F(cap))

    def test_unexposed_count(self):
        X, Y, Z = 500, 750, 751
        C = sum(n*n for n in Counter(first_entry(x) for x in range(1, X+1)).values())
        self.assertEqual(C, 2684)
        groups = defaultdict(list)
        for y in range(1, Z+1):
            groups[first_entry(y)].append(y)
        # Use the full first-entry lists, direct parity cells and all
        # individual comparisons. This check assumes no height floor.
        for D, A, L, expected in ((4, 16, 8, 32), (3, 7, 8, 21), (4, 24, 16, 43)):
            suppliers = set()
            for (_, h, _), group in groups.items():
                known = [y for y in group if y <= Y]
                f = {y for y in known if y%3 == 2}
                selected = [y for y in f if singleton(runs(y, max(h-1, 0)))
                            and height_to_cycle((2*y-1)//3, L)
                            and passes(y, known, ct.STRICT)]
                if len(selected)-F(17, 33)*(len(group)-len(f)) >= F(16, 33):
                    suppliers.add(first_entry((2*selected[0]-1)//3))
            removed = set()
            for source in suppliers:
                z, t, j = source
                for v, h, odds in groups:
                    if z != v:
                        continue
                    d, b = t-h, j-odds
                    if b == 0:
                        hit = d >= D
                    else:
                        k = abs(b).bit_length()-1
                        hit = (F(2)**d/F(3)**b)**3 >= A**3*2**k*(k+1)*(k+2)
                    if hit:
                        removed.add(source)
                        break
            if (D, A) == (4, 16):
                self.assertEqual(len(suppliers), 33)
                self.assertEqual(removed, {first_entry(327)})
                self.assertEqual(first_entry(327), (2, 90, 52))
                self.assertEqual(groups[first_entry(491)], [487, 491])
            self.assertEqual(len(suppliers-removed), expected)
            self.assertEqual(ct.unexposed_upper(X, C, 300, D, A, L), expected)
        for D, A in ((3, 7), (4, 16)):
            bounds = [ct.unexposed_upper(27, 39, h, D, A) for h in (3, 5, 9, 30)]
            self.assertEqual(bounds, sorted(bounds, reverse=True))

    def test_initial_halvings_across_entry(self):
        for r in range(1, 8):
            direct, reverse = {}, {}
            for w in range(1, 501):
                a, b = first_entry(w*2**r), first_entry(w)
                self.assertEqual(direct.setdefault(a, b), b)
                self.assertEqual(reverse.setdefault(b, a), a)
        # Move two of the initial even departures past the first odd.
        for e in range(2, 8):
            for w in range(1, 400, 2):
                v = w << e
                u = v+(1 << (e-2))
                self.assertNotEqual(u%3, v%3)
                self.assertEqual(label(u, e+1), label(v, e+1))
                if first_entry(v)[1] > e+1:
                    self.assertEqual(first_entry(v), first_entry(u))
                if e >= 4:
                    third = u+(1 << (e-4))
                    self.assertEqual(label(third, e+1), label(v, e+1))
                    self.assertEqual({v%3, u%3, third%3}, {0, 1, 2})

    def test_exclusion_in_both_lists(self):
        for D, A, r, L, original, kept, lost in (
                (4, 24, 5, 8, 33, 33, []), (6, 96, 6, 16, 45, 45, []),
                (3, 24, 3, 8, 33, 32, [8]), (4, 48, 5, 16, 45, 44, [32])):
            self.assertEqual(ct.unexposed_upper(500, 2684, 300, D, A, L), original)
            self.assertEqual(ct.unexposed_upper(500, 2684, 300, D, A, L,
                                                image_power=r), kept)
            for v in lost:
                self.assertEqual(first_entry(v), (2, r-1, 0))
                self.assertEqual([w for w in range(1, 752)
                                  if first_entry(w) == first_entry(v)], [v])
                self.assertTrue(height_to_cycle((2*v-1)//3, L))
                self.assertTrue(singleton(runs(v, r-2)))
        for D, A, r in ((3, 24, 3), (4, 48, 5)):
            sizes = [ct.unexposed_upper(27, 39, h, D, A, image_power=r)
                     for h in (3, 5, 9, 30)]
            self.assertEqual(sizes, sorted(sizes, reverse=True))

    def test_exact_even_valuation_and_extra_laps(self):
        # At 64w the first six steps are halvings.  The odd representative
        # and its image give exactly the same counts after seven steps.
        for w in range(1, 601, 2):
            x = 64*w+21
            self.assertEqual(advance(x), 64*advance(w))
            self.assertEqual(label(x, 7), label(64*w, 7))
            if first_entry(64*w)[1] > 7:
                self.assertEqual(first_entry(x), first_entry(64*w))
        self.assertEqual([first_entry(n) for n in (5, 85, 113)],
                         [(2, 3, 1), (2, 7, 1), (2, 9, 2)])
        self.assertEqual(label(5, 5), (2, 2))
        self.assertEqual(label(113, 9), (2, 2))
        # On the ordinary cycle the first image multiple can be above Z.
        self.assertEqual({first_entry(v) for v in (2559, 2624, 2645)}, {(2, 74, 40)})
        self.assertEqual(ct.cutoffs(2559), (3839, 3846))
        self.assertEqual(advance(2645), 3968)
        self.assertEqual([v for v in range(64, 3969, 64)
                          if first_entry(v) == first_entry(3839)], [3968])

    def test_rank_rounding(self):
        for b in range(-60, 61):
            for scale in (1, 2*24**3, 8*12*96**3):
                d, price = ct.rank_term(b, scale)
                target = F(27)**b*scale
                self.assertTrue(F(8)**(d-1) < target <= F(8)**d)
                self.assertEqual(price, F(27)**b / F(8)**d)
        intervals = list(ct.interval_bounds())
        self.assertEqual(len(intervals), 5)
        self.assertTrue(all(0 < after < before for *_, before, after in intervals))
        self.assertGreater(ct.odd_bound(), F('.00199'))

    def test_interval_members(self):
        for X in (13, 40, 71):
            for x in range(1, X+1, 2):
                for depths in ((1, 2), (3, 1), (4, 5), (7, 9)):
                    for a in (1, 2, 4, X//2, X):
                        expected = any(
                            a*2**(d+j) <= 2*X and abs(F(p, 2**(d+j))-a) <= 3**j
                            for p, d in zip((x, advance(x)), depths)
                            for j in range((2*X).bit_length()))
                        self.assertEqual(ct.nearby_member(x, X, [a], depths), expected)
        # Include a start from another piece with a different boundary.
        pieces = list(ct.observe(40, 1))
        part = next(p for p in pieces if 27 in p.vertices)
        other = next(p for p in pieces if 3 in p.vertices)
        self.assertNotEqual(part, other)
        args = part, frozenset(), 27, 1, 8, True
        for starts, hit in ((part.vertices, False),
                            (part.vertices | other.vertices, True)):
            _, info = ct.fragments(*args, nearby=lambda x: ct.nearby_member(
                x, 27, starts, (3, 8)))
            self.assertEqual(next(f.exposed for f in info if 41 in f.group), hit)
        for depths, expected in (((8, 8), 0), ((7, 9), 0), ((10, 11), 33)):
            self.assertEqual(ct.unexposed_upper(500, 2684, 300, 4, 24,
                                                image_power=5, depths=depths), expected)
        with self.assertRaises(ValueError):
            ct.unexposed_upper(14, 16, 1, 4, 24, depths=(0, 1))

    def test_singleton_through_97(self):
        # outlets.py checks all outside arrivals. Here test the resulting piece.
        x = 2516477982266928136191
        path = [x]
        for _ in range(98):
            path.append(advance(path[-1]))
        piece = ct.Piece(frozenset(path), path[-1], frozenset())
        starts = {v for v in path if v <= x}
        self.assertEqual(starts, {x})
        Y = ct.cutoffs(x)[0]
        for D, A, r, L, depths in ((4, 24, 5, 8, (7, 9)), (4, 24, 5, 8, (8, 8)),
                                    (6, 96, 6, 16, (10, 11)), (6, 96, 6, 16, (11, 11)),
                                    (6, 96, 6, 16, (12, 12))):
            for escape in (False, True):
                _, data = ct.fragments(piece, frozenset(), x, 97, L, escape, (D, A),
                                       lambda z: ct.nearby_member(z, x, starts, depths))
                for q in (ct.STRICT, ct.WEAK):
                    self.assertEqual(ct.partition_cost([data], 1, Y, 97, q,
                                                       count=True, image_power=r), 1)
                    self.assertEqual(ct.partition_cost([data], 1, Y, 97, q), 1)
