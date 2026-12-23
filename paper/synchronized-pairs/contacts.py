"""Finite upper bounds for the selected quota square.

Use only actual forward edges.  All weights and budgets use exact arithmetic.
The examples on the ordinary cycle check the inequalities at fixed cutoffs.
They do not assert the height or maximum hypotheses of the open problem.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from typing import NamedTuple


STRICT = F(17, 50)
WEAK = F(3, 8)
LOSS = F(17, 33)


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def parents(z):
    yield 2*z
    if z%3 == 2:
        yield (2*z-1)//3


def control(orbit):
    """Use with tools/kill_test.py. This checks the inverse edges only."""
    values = list(orbit.values)
    if orbit.cycle:
        values.append(values[0])
    if not all(isinstance(v, int) and v > 0 for v in values):
        return False
    chosen = {}
    for i in reversed(range(orbit.n)):
        y, z = values[i:i+2]
        options = tuple(parents(z))
        if y not in options or y%2 != orbit.parity[i]:
            return False
        if orbit.cycle:
            if z in chosen and chosen[z] != y:
                return False
            chosen[z] = y
            if any(p in values and p != y for p in options):
                return False
    return True


def cutoffs(X):
    Y = (3*X+1)//2
    return Y, 501*Y//500


class Piece(NamedTuple):
    vertices: frozenset
    root: int
    cycle: frozenset


def observe(Z, H):
    """Return weak components of the union of paths from starts through Z."""
    if H < 1 or Z < 1:
        raise ValueError("positive cutoff and horizon required")
    edges = {}
    unseen = set()
    for v in range(1, Z+1):
        unseen.add(v)
        for _ in range(H):
            edges[v] = step(v)
            v = edges[v]
            unseen.add(v)
    parts = []
    while unseen:
        out = min(unseen)
        trail = {}
        while out in edges and out not in trail:
            trail[out] = len(trail)
            out = edges[out]
        cycle = frozenset(v for v in trail if trail[v] >= trail.get(out, len(trail)))
        root = min(cycle) if cycle else out
        stack = [root]
        found = set()
        while stack:
            v = stack.pop()
            if v in found:
                continue
            found.add(v)
            stack.extend(u for u in parents(v) if u in edges)
        unseen.difference_update(found)
        parts.append(Piece(frozenset(found), root, cycle))
    return parts


def mandatory(X, Z, H, *, max_nodes=100000, floor=1):
    """Find the same observed piece as observe(Z,H), without scanning to Z.

    An edge from v is exposed iff some positive start through Z reaches
    v at a date strictly below H. No cutoff is imposed on intermediate
    values. The cache is local to this call.
    """
    if H < 1 or not 1 <= X <= Z:
        raise ValueError("positive horizon and a starting vertex through Z required")
    from functools import lru_cache

    @lru_cache(maxsize=200000)
    def exposed(v, remaining):
        if v <= Z:
            return True
        if not remaining or (v+1)*2**remaining > (Z+1)*3**remaining:
            return False
        return any(exposed(u, remaining-1) for u in parents(v))

    v = X
    trail = {}
    while v not in trail and exposed(v, H-1):
        if v < floor:
            raise ValueError("required component goes below its asserted floor")
        if len(trail) >= max_nodes:
            raise OverflowError("incomplete forward trace")
        trail[v] = len(trail)
        v = step(v)
    cycle = frozenset(w for w in trail if trail[w] >= trail.get(v, len(trail)))
    root = min(cycle) if cycle else v
    found = set()
    stack = [root]
    while stack:
        v = stack.pop()
        if v in found:
            continue
        if v < floor:
            raise ValueError("required component goes below its asserted floor")
        if len(found) >= max_nodes:
            raise OverflowError("incomplete inverse exploration")
        found.add(v)
        stack.extend(u for u in parents(v) if exposed(u, H-1))
    exposed.cache_clear()
    return Piece(frozenset(found), root, cycle)


def outside_slots(Y, labels):
    """Count eligible positions in a binary prefix without scanning through Y."""
    used = tuple(v for v in labels if favorable(v, Y))

    def capacity(residue, level):
        modulus = 1 << level
        # y = residue + modulus*t must be 2 modulo 3.
        y = residue+modulus*((2-residue)*modulus % 3)
        count = max(0, 1+(Y-y)//(3*modulus))
        return count-sum(v%modulus == residue for v in used)

    return capacity


def paths(part, escape):
    """Empty means off cycle. Every other option is one common reverse path."""
    if part.cycle:
        if not escape:
            yield part.cycle
        return
    yield frozenset()
    if escape:
        return
    stack = [(part.root, frozenset())]
    while stack:
        v, old = stack.pop()
        if v%3 == 0:
            continue
        path = old | {v}
        # Permit the path to leave the observed tree, even if a closure
        # would later rule it out. This only enlarges the upper estimate.
        yield path
        stack.extend((w, path) for w in parents(v)
                     if w in part.vertices and w not in path)


def project(part, path):
    """Keys are (first boundary vertex, time to it, odd count to it)."""
    labels = {v: (v, 0, 0) for v in path or (part.root,)}
    for v in part.vertices:
        trail = []
        while v not in labels:
            trail.append(v)
            v = step(v)
        z, t, b = labels[v]
        for w in reversed(trail):
            t += 1
            b += w%2
            labels[w] = (z, t, b)
    return labels


def gap(y, length, escape):
    """A negative answer certifies a gap violation already seen."""
    odds = run = 0
    limit = 2
    for _ in range(length):
        if y%2:
            if not odds and run >= 2:
                return False
            odds += 1
            run = 0
            if odds > 1:
                limit *= 3
        else:
            run += 1
            if run >= limit and (odds or escape):
                return False
        y = step(y)
    return True


def height(x, H, L, escape):
    """Check only prefixes with distinct preceding inputs."""
    if not x%2:
        raise ValueError("the multiplier test requires an odd parent")
    seen = set()
    b = 0
    for i in range(1, H+1):
        if x in seen:
            break
        seen.add(x)
        b += x%2
        k = b.bit_length()-1
        w = (1 << k)*(k+1)*(k+2)
        c = 1 if escape else i+1
        if 8**i >= L**3*27**b*w*c:
            return False
        x = step(x)
    return True


def favorable(y, Y):
    return y <= Y and y%3 == 2


def quota(f, u):
    return max(F(0), f-LOSS*u)


def weights(group, Y, H):
    """The group has one projected label. Keep all its members through Z."""
    w = {y: F(int(favorable(y, Y))) for y in group}
    state = {y: (y, 0) for y in group}
    for _ in range(H):
        if len(set(state.values())) == 1:
            break
        blocks = defaultdict(list)
        for y in group:
            v, b = state[y]
            state[y] = step(v), b+v%2
            blocks[state[y]].append(y)
        for members in blocks.values():
            if len(members) == 1:
                continue
            f = sum(favorable(y, Y) for y in members)
            target = quota(f, len(members)-f)
            old = sum(w[y] for y in members)
            assert old >= target
            if old > target:
                for y in members:
                    w[y] *= target/old
    return w


def pareto(table, maximize=True):
    """Retain strict improvements as the nonnegative budget increases."""
    best = None
    out = {}
    for cost, value in sorted(table.items()):
        if best is None or (value > best if maximize else value < best):
            out[cost] = best = value
    return out


def repair(known, prizes, pool, q):
    """Maximum passing weight with at most v extra favorable integers.

    Return only the budgets at which the optimum increases.  The pool never
    changes the observed weights. It is used only in the frequency test.
    """
    if q not in (STRICT, WEAK):
        raise ValueError("unsupported frequency threshold")
    if not prizes:
        return {0: F(0)}

    def capacity(residue, level):
        if callable(pool):
            return pool(residue, level)
        return sum(y%(1 << level) == residue for y in pool)

    def tree(cell, level, odds):
        total = sum((prizes.get(y, 0) for y in cell), F(0))
        u = sum(y%3 != 2 for y in cell)
        if not total or not u:
            return {0: total}
        need = 0
        if odds >= 2:
            f = len(cell)-u
            threshold = 17*u//33+1 if q == STRICT else (3*u+4)//5
            need = max(0, threshold-f)
        if need > capacity(cell[0]%(1 << level), level):
            return {0: F(0)}
        children = []
        for bit in (0, 1):
            live = [y for y in cell if (y >> level) & 1 == bit]
            if not live:
                continue
            v = live[0]
            for _ in range(level):
                v = step(v)
            children.append(tree(live, level+1, odds+v%2))
        if len(children) == 1:
            children.append({0: F(0)})
        result = {0: F(0)}
        for i, a in children[0].items():
            for j, b in children[1].items():
                # Unused positions may pad the current cell freely.
                cost = max(i+j, need)
                result[cost] = max(result.get(cost, 0), a+b)
        return pareto(result)

    return tree(list(known), 0, 0)


class Row(NamedTuple):
    s: int
    f: int
    u: int
    table: dict

    def passing(self, v):
        return max(w for t, w in self.table.items() if t <= v)


class Fragment(NamedTuple):
    s: int
    group: tuple
    eligible: tuple
    depth: int
    exposed: bool = False


def visible(source, targets, D, A):
    """Witness of a large signed displacement to the same boundary."""
    z, t, j = source
    for other, length, odds in targets:
        if z != other:
            continue
        d, b = t-length, j-odds
        if b == 0:
            if d >= D:
                return True
            continue
        k = abs(b).bit_length()-1
        w = (1 << k)*(k+1)*(k+2)
        if (8**max(0, d)*27**max(0, -b)
                >= 8**max(0, -d)*27**max(0, b)*A**3*w):
            return True
    return False


def fragments(part, path, X, H, L, escape, thresholds=None, nearby=None):
    """Keep all known image members, including those rejected by the masks."""
    Y, Z = cutoffs(X)
    labels = project(part, path)
    sources, images = defaultdict(list), defaultdict(list)
    for v, key in labels.items():
        if v <= X:
            sources[key].append(v)
        if v <= Z:
            images[key].append(v)
    out = []
    used = set()
    for source_label, source in sources.items():
        marked = (thresholds is not None and visible(source_label, images, *thresholds))
        odd = [x for x in source if x%2]
        if not odd:
            out.append(Fragment(len(source), (), (), 0, marked))
            continue
        # Test every odd parent, even when its own image fails selection.
        if nearby is not None and any(nearby(x) for x in odd):
            marked = True
        key = labels[step(odd[0])]
        assert key not in used
        used.add(key)
        group = images[key]
        assert set(step(x) for x in odd) == {v for v in group if favorable(v, Y)}
        segment = max(0, key[1]-bool(path))
        eligible = tuple(step(x) for x in odd if gap(step(x), segment, escape)
                         and height(x, H, L, escape))
        out.append(Fragment(len(source), tuple(group), eligible, key[1], marked))
    return labels, tuple(out)


def rows(part, path, X, H, L, q=STRICT, escape=False, proportional=True,
         selected=None):
    """Observed sources, actual image lists and common placement bounds."""
    Y = cutoffs(X)[0]
    labels, info = fragments(part, path, X, H, L, escape)
    pool = (outside_slots(Y, labels) if selected is None else
            [step(x) for x in selected if x%2 and x not in labels])
    out = []
    for s, group, eligible, _, _ in info:
        known = [v for v in group if v <= Y]
        prior = weights(group, Y, H) if proportional else None
        prizes = {y: prior[y] if proportional else F(1) for y in eligible}
        table = repair(known, prizes, pool, q)
        f = sum(favorable(y, Y) for y in group)
        out.append(Row(s, f, len(group)-f, table))
    return out


def root_cost(data, C):
    """Guaranteed missing square using just the mandatory piece.

    The extra size for this bound counts only outside odd parents. Additional
    even parents cannot help. None indicates an impossible assignment.
    """
    slack = C-sum(r.s**2 for r in data)
    if slack < 0:
        return None
    costs = {0: F(0)}
    fixed = F(0)
    for s, f, u, table in data:
        choices = {}
        for v, current in table.items():
            extra = (s+v)**2-s*s
            if extra > slack:
                continue
            upper = min(current+v, quota(f+v, u))
            choices[extra] = (s+v)**2-upper**2
        choices = pareto(choices, False)
        if len(choices) == 1:
            fixed += choices[0]
            continue
        combined = {}
        for i, a in costs.items():
            for j, b in choices.items():
                if i+j <= slack:
                    k = i+j
                    combined[k] = min(combined.get(k, C+1), a+b)
        costs = pareto(combined, False)
    return fixed+min(costs.values())


def root_upper(X, C, H, L=8, q=STRICT, escape=False, proportional=True):
    """Bound R_P using only the piece containing X, with optional other pieces."""
    Z = cutoffs(X)[1]
    part = (next(p for p in observe(Z, H) if X in p.vertices) if Z <= 4096
            else mandatory(X, Z, H))
    best = None
    for path in paths(part, escape):
        data = rows(part, path, X, H, L, q, escape, proportional)
        missing = root_cost(data, C)
        if missing is not None and (best is None or C-missing > best):
            best = C-missing
    return best


def cross_cost(data, C):
    """Maximum square for fixed projected labels. The count v includes evens."""
    slack = C-sum(r.s*r.s for r in data)
    if slack < 0 or slack%2:
        return None
    opts = {0: F(0)}
    for row in data:
        s = row.s
        # Outside size v forces both orientations in the residual count.
        end = min(isqrt(C)-s, slack//(2*s))
        choices = [(s*v, F(s+v, s)*row.passing(v)**2) for v in range(end+1)]
        combined = {}
        for i, a in opts.items():
            for j, b in choices:
                k = i+j
                if k > slack:
                    break
                combined[k] = max(combined.get(k, -1), a+b)
        opts = combined
    return opts.get(slack)


def configurations(X, H, escape):
    """Each included piece has a single path, shared by all its sources."""
    from itertools import product
    parts = observe(cutoffs(X)[1], H)
    options = []
    for part in parts:
        guesses = list(paths(part, escape))
        if X not in part.vertices:
            guesses.append(None)
        options.append(guesses)
    for choice in product(*options):
        yield [(p, g) for p, g in zip(parts, choice) if g is not None]


def joint_upper(X, C, H, L=8, q=STRICT, escape=False, proportional=True):
    """Exhaustive small-instance check of the all-piece bound.

    Enforce the two orientations, but omit cubic budgets at other cutoffs.
    The pool of favorable positions is specific to the chosen pieces.
    """
    best = None
    for pieces in configurations(X, H, escape):
        selected = [x for p, _ in pieces for x in p.vertices if x <= X and x%2]
        data = [r for p, g in pieces
                for r in rows(p, g, X, H, L, q, escape, proportional, selected)]
        candidate = cross_cost(data, C)
        if candidate is not None and (best is None or candidate > best):
            best = candidate
    return best


class Tree(NamedTuple):
    net: int
    value: F
    children: tuple


def combine(left, right):
    net = left.net+right.net
    if net <= 0:
        return F(0)
    total = max(0, left.net)+max(0, right.net)
    return (left.value+right.value)*F(net, total)


def merger_tree(piece, Y, H, selected):
    """Actual binary hierarchy of one image fragment. Freeze through H."""
    nodes = {(v, 0): Tree(33 if favorable(v, Y) else -17,
                          F(int(v in selected)), ()) for v in piece.group}
    for t in range(1, piece.depth+1):
        if len(nodes) == 1:
            break
        next_nodes = {}
        for (v, b), node in nodes.items():
            key = step(v), b+v%2
            if key in next_nodes:
                other = next_nodes[key]
                children = (other, node) if t > H else ()
                node = Tree(node.net+other.net, combine(node, other), children)
            next_nodes[key] = node
        nodes = next_nodes
    assert len(nodes) == 1
    return next(iter(nodes.values()))


def common_tree(trees):
    """Exact optimum among binary hierarchies restricting to the given ones."""
    from functools import lru_cache
    from itertools import product

    @lru_cache(maxsize=None)
    def best(roots):
        if len(roots) == 1:
            return roots[0]
        net = sum(r.net for r in roots)
        if net <= 0:
            return Tree(net, F(0), ())
        options = []
        for tree in roots:
            pairs = [(tree, None), (None, tree)]
            if tree.children:
                pairs.extend((tree.children, tree.children[::-1]))
            options.append(pairs)
        value = F(0)
        for split in product(*options):
            left = tuple(x for x, _ in split if x)
            right = tuple(x for _, x in split if x)
            if left and right:
                value = max(value, combine(best(left), best(right)))
        return Tree(net, value, ())

    return best(tuple(trees)).value if trees else F(0)


def class_selection(group, Y, q):
    """Pooled frequency denominators on all image fragments in a class."""
    known = [v for r in group for v in r.group if v <= Y]
    selected = set()
    for row in group:
        for y in row.eligible:
            # A single unit prize asks whether y passes every original cell.
            if repair(known, {y: F(1)}, (), q)[0]:
                selected.add(y)
    return selected


def class_weight(group, Y, H, q):
    selected = class_selection(group, Y, q)
    trees = [merger_tree(r, Y, H, selected) for r in group if r.group]
    return common_tree(trees)


def partition_cost(parts, C, Y, H, q, *, count=False, image_power=None):
    """Partition the sources. Each class uses at most one per piece."""
    from functools import lru_cache
    from itertools import product

    @lru_cache(maxsize=None)
    def score(group):
        if not count:
            return class_weight(group, Y, H, q)**2
        if any(r.exposed for r in group):
            return 0
        if image_power is not None and any(y % 2**image_power == 0
                                           for r in group for y in r.group):
            return 0
        u = sum(not favorable(y, Y) for r in group for y in r.group)
        return int(33*len(class_selection(group, Y, q))-17*u >= 16)

    @lru_cache(maxsize=None)
    def best(pieces, left):
        if left == 0:
            return sum(score((r,)) for p in pieces for r in p)
        if len(pieces) < 2 or left < 0 or left%2:
            return None
        first = pieces[0][0]
        options = [(None,)+tuple(dict.fromkeys(p)) for p in pieces[1:]]
        value = None
        for more in product(*options):
            group = (first,)+tuple(r for r in more if r is not None)
            extra = sum(r.s for r in group)**2-sum(r.s*r.s for r in group)
            if extra > left:
                continue
            rest = []
            for p, r in zip(pieces, (first,)+more):
                if r is not None:
                    j = p.index(r)
                    p = p[:j]+p[j+1:]
                if p:
                    rest.append(p)
            tail = best(tuple(rest), left-extra)
            if tail is not None:
                candidate = tail+score(group)
                if value is None or candidate > value:
                    value = candidate
        return value

    slack = C-sum(r.s*r.s for p in parts for r in p)
    return best(tuple(p for p in parts if p), slack)


def partition_upper(X, C, H, L=8, q=STRICT, escape=False):
    """All-piece bound with a single partition and the known merger trees."""
    Y = cutoffs(X)[0]
    best = None
    for pieces in configurations(X, H, escape):
        parts = [fragments(p, g, X, H, L, escape)[1] for p, g in pieces]
        candidate = partition_cost(parts, C, Y, H, q)
        if candidate is not None and (best is None or candidate > best):
            best = candidate
    return best


def nearby_member(x, X, starts, depths):
    """Test source and image against the union of the chosen positive starts."""
    for p, depth in zip((x, step(x)), depths):
        factor = radius = 1 << depth
        while factor <= 2*X:
            lo = max(1, (p-radius+factor-1)//factor)
            hi = min(p+radius, 2*X)//factor
            if any(lo <= v <= hi for v in starts):
                return True
            factor *= 2
            radius *= 6
    return False


def unexposed_upper(X, C, H, D, A, L=8, q=STRICT, escape=False, image_power=None,
                    *, depths=None):
    """Count classes with floor >= 16/33 after the specified exclusions.

    depths=(u,v) rejects a class if any odd parent through X or its image
    has a nearby member of any chosen piece at the indicated scales.
    """
    if image_power is not None and image_power < 1:
        raise ValueError("image_power must be positive when specified")
    if depths is not None and (len(depths) != 2 or min(depths) < 1):
        raise ValueError("supply two positive starting depths")
    if D < 1 or A <= 1:
        raise ValueError("require D >= 1 and A > 1")
    Y = cutoffs(X)[0]
    best = None
    for pieces in configurations(X, H, escape):
        nearby = None
        if depths is not None:
            starts = {v for p, _ in pieces for v in p.vertices if v <= X}

            def nearby(x):
                return nearby_member(x, X, starts, depths)

        data = [fragments(p, g, X, H, L, escape, (D, A), nearby)[1]
                for p, g in pieces]
        candidate = partition_cost(data, C, Y, H, q, count=True,
                                   image_power=image_power)
        if candidate is not None and (best is None or candidate > best):
            best = candidate
    return best


def rank_term(b, scale=1):
    """Least d with 8**d >= scale * 27**b, and the exact price at d."""
    n, t = (27**b, 1) if b >= 0 else (1, 27**(-b))
    z = n*scale
    d = (z.bit_length()-t.bit_length())//3
    if t << max(0, 3*d) < z << max(0, -3*d):
        d += 1
    price = F(n << max(0, -3*d), t << max(0, 3*d))
    assert price*scale <= 1 < 8*price*scale
    return d, price


def rank_sum(A, sign, blocks=11):
    """Upper on sum (3**b/2**d_b)**3 for nonzero ranks of one sign."""
    assert sign in (-1, 1)
    total = F(0)
    for b in range(1, 1 << blocks):
        k = b.bit_length()-1
        w = (1 << k)*(k+1)*(k+2)
        total += rank_term(sign*b, A**3*w)[1]
    return total+F(1, (blocks+1)*A**3)


def signed_cost(depth, A, blocks=11):
    rho = F(257, 250)
    return rho**3*(F(1, 8**depth)+rank_sum(A, -1, blocks)
                   + F(8, 7)*rank_sum(A, 1, blocks))


def phase_bound():
    """Worst average of 53 consecutive terms, then allow block remainders."""
    prices = [rank_term(b)[1] for b in range(-52, 53)]
    g = max(sum(prices[i:i+53]) for i in range(53))/53
    upper = g+(1-g)*F(52, 2048)
    assert g < F('.430399') and upper < F('.444861')
    return upper


def record_cost(D, A, r):
    """Signed cost after excluding image multiples of 2**r at all heights."""
    assert D >= 1 and r >= 1 and rank_term(1, 2*A**3)[0]-1 >= max(D, r)
    # If even D >= r, an exact initial valuation D forces an image multiple.
    zero = D+int(D%2 == 0 and D >= r)
    total = F(1, 8**zero)
    record = D
    for k in range(1, 2048):
        j = k.bit_length()-1
        scale = A**3*(1 << j)*(j+1)*(j+2)
        if k > 1:
            total += rank_term(k, scale)[1]
        d, term = rank_term(-k, scale)
        if d+k < record:
            record = d+k
            total += term
    return F(257, 250)**3*(total+2*phase_bound()/(12*A**3))


def interval_cost(u, v):
    """Earliest failing interval at depths u (source) and v (image)."""
    assert 1 <= min(u, v) <= max(u, v) <= 12
    assert 1000*(2**12*6**18+1) < 2**71
    t = F(5, 2)*F(3, 4)**18
    a, b = F('1.001')**3, F('1.501')**3
    return ((F(7, 2)*a+(8-a)*t)/4**u
            + ((F(7, 3)+F(5, 6*2**v))*b+(8-b)*F(2, 3)*t)/4**v)


def interval_bounds():
    """Strict lower bounds using the two unconditional supply inputs."""
    for D, A, r, supply, debit, lower, choices in (
            (4, 24, 5, '.00066', '.000293981262', '.0002541254',
             [(8, 8, '.0000778209'), (7, 9, '.0000035543')]),
            (6, 96, 6, '.000021', '.000000967293', '.0000060460',
             [(11, 11, '.0000032935'), (10, 11, '.0000007121'),
              (12, 12, '.0000053579')])):
        signed = record_cost(D, A, r)
        before = F(supply)-signed-F('1.542001')**3/8**r
        assert signed < F(debit) and before > F(lower)
        for u, v, bound in choices:
            after = before-interval_cost(u, v)
            assert after > F(bound)
            yield D, A, r, u, v, before, after


def odd_bound():
    """Unselected odd integers at either cubic maximum with M <= 2.05."""
    assert F(2*6**21, 9*2**71) < F('.000003')
    assert F(16*6**21+1, 2**71) < F('.00015')
    a, b = F('1.000003')**3, F('1.50015')**3
    t = F(5, 2)*F(3, 4)**21
    cost = ((F(21, 16)*a+(8-a)*t/9)/4
            + ((F(7, 3)+F(5, 96))*b+(8-b)*F(2, 3)*t)/256)
    remaining = F(20, 41)-F(1, 8)-cost
    assert cost < F('.360814') and remaining > F('.00199')
    return remaining


def limits():
    """Conditional comparison with the two stronger price inputs in the guide."""
    a = F(6, 7)
    price = 16*(1+a/8+(a/8)**2)/(1+a+a**2)
    assert price == F(877, 127)
    for D, A, threshold, loss, count, diagonal in (
            (3, 7, '.0401798', '.037925', '.0002818', '.00009938'),
            (4, 24, '.0023598', '.00232512', '.00000433', '.00000152')):
        upper = price*signed_cost(D, A)
        q = F(threshold)-upper
        assert upper < F(loss)
        assert q/8 > F(count) and q*16/363 > F(diagonal)
        yield D, A, upper, q/8, q/16, q*16/363


def halving_bounds():
    """Prices for whole image labels. The last two rows assume the guide inputs."""
    rho, a = F(257, 250), F(6, 7)
    small, large = F('1.503001'), F('1.542001')
    assert F(501, 500)*(3+F(1, 2**71))/2 < small
    assert rho*(3+F(4, 2**71))/2 < large
    # A multiple of four either occupies a singleton or forces n < d.
    for d in range(1, 9):
        s = F(max(0, 4*d-d*d), 3)
        for n in range(1, d+1):
            if d == 1 or n < d:
                assert 8*n+s-d*d <= 8
    for D, A, r, floor, lower in (
            (4, 24, 5, '.00066', '.0002114'),
            (6, 96, 6, '.000021', '.00000175')):
        residual = F(floor)-signed_cost(D, A)-large**3/8**r
        assert residual > F(lower)
        yield 'all heights', D, A, r, residual
    for D, A, r, price, debit, residual, lower in (
            (3, 24, 3, '.0401798', '.023090701', '.00194324', '.00012145'),
            (4, 48, 5, '.0023598', '.000360793', '.000105775', '.00000661')):
        cost = 8*(small**3+large**3*(a/8+(a/8)**2))/(8**r*(1+a+a*a))
        remaining = F(price)-F(877, 127)*signed_cost(D, A)-cost
        assert cost < F(debit) and remaining > F(residual)
        assert remaining/16 > F(lower)
        yield 'conditional through Z', D, A, r, remaining/16


if __name__ == '__main__':
    for D, A, r, u, v, before, after in interval_bounds():
        print('D, A, r, u, v, before and after intervals',
              D, A, r, u, v, float(before), float(after))
    print('odd starts with both neighbors excluded', float(odd_bound()))
    for mode, D, A, r, lower in halving_bounds():
        print('halvings, label lower', mode, D, A, r, float(lower))
    for D, A, limit in ((4, 16, '.000621'), (6, 64, '.00000971')):
        result = signed_cost(D, A)
        assert result < F(limit)
        print('signed displacement', D, A, float(result))
    for row in limits():
        print('conditional debit, residual count, labels, diagonal',
              row[:2], *[float(v) for v in row[2:]])
    for D, A, L, limit in ((4, 16, 8, 32), (3, 7, 8, 21), (4, 24, 16, 43)):
        assert unexposed_upper(500, 2684, 300, D, A, L) == limit
        print('ordinary cycle X=500, D, A, L, unexposed labels', D, A, L, limit)
    assert partition_upper(14, 16, 1) == 6
    assert partition_upper(14, 16, 6) == F(5701, 1089)
    print('shared partition for X=14 at horizons 1 and 6', 6, F(5701, 1089))
    for X, C, H, U, V in (
            (14, 16, 1, 12, 15), (14, 16, 3, 6, 6),
            (14, 16, 6, F(5701, 1089), F(5701, 1089)),
            (17, 21, 5, F(6790, 1089), F(5957, 1089)),
            (17, 21, 9, F(5957, 1089), F(5957, 1089))):
        assert (joint_upper(X, C, H), root_upper(X, C, H)) == (U, V)
        print('ordinary cycle X, C, H, U, V', X, C, H, U, V)
