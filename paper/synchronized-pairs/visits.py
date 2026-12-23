"""Residue restrictions in a finite tree of Collatz groups (Python 3.9+).

Examples:
    python3 -B visits.py --test 2 24
    python3 -B visits.py --compare --test 1 22 --test 2 24
    python3 -B visits.py --compare --relax 1.01 --json
    python3 -B visits.py --check

A test gives the number of low bits and the budget for the sum of Q_i/s_i.
The default tests use integer masses. With --relax, upper bounds allow real
masses and witnesses still use integers. The bounds can differ. All tests
are finite and preserve the original group capacities.
"""
import argparse
import json
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil
from operator import le, lt

if __package__:
    from .mergers import Row
else:
    from mergers import Row


class Supply:
    def __init__(self, row, *, integral=True):
        self.row = row
        self.integral = integral
        self.paths = {x: tuple(enumerate(row.paths[x])) for x in row.eligible}
        self.q = {x: tuple(F(2**i, 3**j) for i, (_, j) in path[:-1])
                  for x, path in self.paths.items()}

    def fill(self, order):
        """Greedily fill leaves in the given order up to every ancestor cap."""
        used = defaultdict(int)
        weights = {}
        for x in order:
            path = self.paths[x]
            amount = min(self.row.cap[u] - used[u] for u in path)
            if amount:
                weights[x] = amount
                for u in path:
                    used[u] += amount
        return weights

    @lru_cache(maxsize=32768)
    def rank(self, subset):
        """Maximum mass on a frozenset of eligible leaves."""
        return sum(self.fill(subset).values())

    def price(self, reusable, separate=()):
        """Maximum weighted sum. Each request is (set, nonnegative price).

        Inside each family of separate requests a unit can be spent only once.
        Reuse across families is allowed. This does not enforce indivisible
        assignment of whole residue classes to requests.
        """
        scores = {}
        for x in self.paths:
            score = sum(v for group, v in reusable if x in group)
            for family in separate:
                score += max((v for group, v in family if x in group), default=0)
            scores[x] = score
        order = sorted(scores, key=scores.get, reverse=True)
        return sum(scores[x]*m for x, m in self.fill(order).items())

    def chain(self, x, bits, allowed):
        """Combine consecutive dates with the same eligible suppliers."""
        result = {}
        for u, q in zip(self.paths[x], self.q[x]):
            group = frozenset(y for y in self.row.groups[u].intersection(allowed)
                              if (y-x) % (1 << bits) == 0)
            result[group] = result.get(group, 0) + q
        return [(g, q, self.rank(g)) for g, q in result.items()]

    def minimum(self, x, bits, allowed):
        return sum(q/cap for _, q, cap in self.chain(x, bits, allowed))

    def prune(self, allowed, tests, *, strict_bits=()):
        """Simultaneous deletions by the individual path minima."""
        rules = [(k, limit, lt if k in strict_bits else le) for k, limit in tests]
        allowed = frozenset(allowed)
        trace = []
        while True:
            trace.append((len(allowed), self.rank(allowed)))
            keep = frozenset(x for x in allowed if all(
                passes(self.minimum(x, k, allowed), limit) for k, limit, passes in rules))
            if keep == allowed:
                return allowed, trace
            allowed = keep

    def demands(self, x, allowed, tests):
        """Lower bounds from (14.3), rounded only for integral allocations."""
        result = {}
        for k, limit in tests:
            path = self.chain(x, k, allowed)
            slack = limit - sum(q/cap for _, q, cap in path)
            if slack < 0:
                raise ValueError("apply the individual path test first")
            for j, (group, _, _) in enumerate(path):
                remaining, used, need = slack, 0, 0
                for _, q, cap in reversed(path[:j+1]):
                    used += q
                    remaining += q/cap
                    need = max(need, used/remaining)
                result[group] = max(ceil(need) if self.integral else need,
                                    result.get(group, 0))
        return result

    def sibling(self, x, bits, limit, allowed, h):
        """Required mass with the opposite next bit through time h.

        Return the eligible set, least integer passing the lower-bound test,
        and costs just below and at that value. None means the path fails
        even with the entire permitted set.
        """
        terms = []
        for i, (u, q) in enumerate(zip(self.paths[x], self.q[x])):
            coarse = frozenset(z for z in self.row.groups[u].intersection(allowed)
                               if (z-x) % 2**bits == 0)
            fine = frozenset(z for z in coarse if (z-x) % 2**(bits+1) == 0)
            if i == h:
                opposite = coarse - fine
            terms.append((q, self.rank(coarse), self.rank(fine)))
        if not 0 <= h < len(terms):
            raise ValueError("date outside the departures")

        def cost(d):
            return sum(q/min(v, u+d) if i <= h else q/v
                       for i, (q, v, u) in enumerate(terms))

        lo, hi = -1, self.rank(opposite)
        if cost(hi) > limit:
            return opposite, None, cost(hi), None
        while hi-lo > 1:
            mid = (hi+lo)//2
            if cost(mid) > limit:
                lo = mid
            else:
                hi = mid
        return opposite, hi, cost(lo) if hi else None, cost(hi)

    def split_cost(self, bits, allowed, anchors):
        """Q-weight of distinct possible splits touching any specified anchor."""
        splits = {}
        for x in anchors:
            for u, q in zip(self.paths[x], self.q[x]):
                key = (u, x % 2**bits)
                if key not in splits and any(
                        (z-x) % 2**(bits+1) == 2**bits
                        for z in self.row.groups[u].intersection(allowed)):
                    splits[key] = q
        return sum(splits.values(), F(0))


    def conflicts(self, allowed, tests):
        """Find pairs of anchors that cannot both have positive mass."""
        demands = {x: self.demands(x, allowed, tests) for x in allowed}
        for x, y in combinations(sorted(allowed), 2):
            best = None
            for g, d in demands[x].items():
                for h, e in demands[y].items():
                    if g <= h or h <= g:
                        continue
                    available = self.rank(g | h) + self.rank(g & h)
                    excess = d + e - available
                    if excess > 0 and (best is None or excess > best[0]):
                        best = (excess, g, d, h, e, available)
            if best:
                yield x, y, best

    def check_allocation(self, weights, tests):
        """Recount the original groups and all denominators directly."""
        if any(x not in self.paths or type(m) is not int or m <= 0
               for x, m in weights.items()):
            raise ValueError("expected positive integer weights on eligible starts")
        for u, group in self.row.groups.items():
            if sum(weights.get(x, 0) for x in group) > self.row.cap[u]:
                raise ValueError("capacity exceeded", u)
        costs = {}
        for k, limit in tests:
            for x in weights:
                cost = F(0)
                for i, (v, j) in enumerate(self.row.paths[x][:-1]):
                    mass = sum(m for y, m in weights.items()
                               if self.row.paths[y][i] == (v, j) and
                               y % 2**k == x % 2**k)
                    cost += F(2**i, 3**j * mass)
                if cost > limit:
                    raise ValueError("path cost exceeds budget", k, x, cost)
                costs[k, x] = cost
        return costs

    def upper_bound(self, tests, *, strict_bits=()):
        """A weak conflict is also valid when path budgets are strict."""
        allowed, trace = self.prune(self.paths, tests, strict_bits=strict_bits)
        upper, best, branches = trace[-1][1], None, [allowed]
        for x, y, failure in self.conflicts(allowed, tests):
            left, lt = self.prune(allowed - {x}, tests, strict_bits=strict_bits)
            right, rt = self.prune(allowed - {y}, tests, strict_bits=strict_bits)
            value = max(lt[-1][1], rt[-1][1])
            if best is None or (value, -failure[0]) < (upper, -best[2][0]):
                upper, best, branches = value, (x, y, failure, lt, rt), [left, right]
        return trace, best, upper, branches + ([allowed] if best else [])

    def search(self, tests):
        """Use the best one-pair split. The witness is a separate lower bound."""
        trace, best, upper, branches = self.upper_bound(tests)
        witness = {}
        for branch in branches:
            if sum(witness.values()) == upper:
                break
            def priority(x):
                return -max(self.minimum(x, k, branch)/b for k, b in tests), x
            # Priority orders are only a search heuristic. Every witness is
            # checked against the actual paths and every original capacity.
            for modulus in [0] + list(range(1, 17)):
                if modulus:
                    order = sorted(branch, key=lambda x: (x % modulus, x))
                else:
                    order = sorted(branch, key=priority)
                candidate = self.fill(order)
                try:
                    self.check_allocation(candidate, tests)
                except ValueError:
                    continue
                if sum(candidate.values()) > sum(witness.values()):
                    witness = candidate
                break
        return trace, best, upper, witness


def missing_suppliers(supply, tests, excluded):
    """Find an opposite-bit demand that becomes impossible after exclusions."""
    current, _ = supply.prune(supply.paths, tests)
    for bits, limit in tests:
        if not any(k == bits+1 for k, _ in tests):
            continue
        others = [(k,b) for k,b in tests if (k,b) != (bits,limit)]
        after, _ = supply.prune(current - set(excluded), others)
        for x in sorted(after):
            if supply.minimum(x, bits, after) <= limit:
                continue
            group, need, _, _ = supply.sibling(x, bits, limit, current, supply.row.t-1)
            left = supply.rank(group & after)
            if need is not None and left < need:
                yield x, bits, group, need, left


def bounds(supply, tests):
    trace, best, upper, w = supply.search(tests)
    result = dict(tests=tests, trace=trace, upper=upper, lower=sum(w.values()), witness=w)
    if best:
        x, y, (_, g, d, h, e, cap), left, right = best
        result["conflict"] = dict(starts=[x, y], sets=[sorted(g), sorted(h)],
                                  demands=[d, e], capacity=cap, traces=[left, right])
    return result


def sensitivity(supply, tests, original, factor):
    """Certify the first change using strict inequalities at a witness cost."""
    if supply.integral or factor <= 1:
        raise ValueError("use a factor above one and real upper bounds")
    larger = [(k, b*factor) for k, b in tests]
    end = bounds(supply, larger)
    result = dict(factor=factor, relaxed=end, status="undecided")
    if end["upper"] == original["lower"]:
        result["status"] = "constant"
    elif end["lower"] > original["upper"] and original["upper"] == original["lower"]:
        costs = supply.check_allocation(end["witness"], larger)
        peak, k, x = max((costs[k, x]/b, k, x) for k, b in tests for x in end["witness"])
        # First try the more useful statement with every other budget
        # independently anywhere in [1, factor] times its original value.
        box = all(i == k or costs[i, y] <= b for i, b in tests for y in end["witness"])
        if box:
            limits = [(i, b*(peak if i == k else factor)) for i, b in tests]
            before = supply.upper_bound(limits, strict_bits={k})[2]
            box = before == original["lower"]
        if not box:
            limits = [(i, b*peak) for i, b in tests]
            before = supply.upper_bound(limits, strict_bits={i for i, _ in tests})[2]
        if before == original["lower"] and peak > 1:
            result.update(status="first_jump", first_factor=peak, bits=k, start=x,
                          independent_factors=box, strict_upper=before, jump_lower=end["lower"],
                          jump_upper=end["upper"])
    return result


def comparison(supply, tests, *, compare=False, relax=None):
    """Use attained single-test totals against a joint upper bound."""
    joint = bounds(supply, tests)
    result = dict(scope="finite_group", mass="integer" if supply.integral else "real",
                  group=[supply.row.t, *supply.row.root[1]], starts=len(supply.row.paths),
                  joint=joint)
    if compare:
        singles = [bounds(supply, [test]) for test in tests]
        base = min(item["lower"] for item in singles)
        loss = max(0, base-joint["upper"])
        result.update(singles=singles, single_lower=base,
                      single_upper=min(item["upper"] for item in singles),
                      loss_lower=loss, relative_loss_lower=F(loss, base) if base else None)
        if "conflict" in joint and supply.integral:
            result["lost_suppliers"] = [
                dict(excluded=y, start=x, bits=k, suppliers=sorted(g), need=d, left=r)
                for y in joint["conflict"]["starts"]
                for x, k, g, d, r in missing_suppliers(supply, tests, [y])]
    if relax is not None:
        result["sensitivity"] = sensitivity(supply, tests, joint, relax)
        if compare and base:
            # Every single-test optimum can only rise. The relaxed joint
            # upper covers every independent choice inside this box.
            worst = result["sensitivity"]["relaxed"]["upper"]
            result["box_loss_lower"] = F(max(0, base-worst), base)
    return result


def print_comparison(result):
    print("Finite group", *result["group"], "with", result["mass"], "masses")
    for item in result.get("singles", []) + [result["joint"]]:
        label = ", ".join(f"k={k} with budget {v}" for k, v in item["tests"])
        print(label, "individual path bound", item["trace"][-1][1],
              "joint upper", item["upper"], "attained", item["lower"])
    if result.get("loss_lower"):
        print("Loss relative to the strongest single condition is at least",
              result["loss_lower"], "units. Relative loss at least", result["relative_loss_lower"])
    for r in result.get("lost_suppliers", []):
        print("Excluding", r["excluded"], "leaves", r["left"], "units for", r["start"],
              "which requires at least", r["need"], "from", r["suppliers"],
              "with the opposite bit at position", r["bits"])
    if "sensitivity" in result:
        s = result["sensitivity"]
        print("At factor", s["factor"], "upper", s["relaxed"]["upper"],
              "attained", s["relaxed"]["lower"], "status", s["status"])
        if "box_loss_lower" in result:
            print("Guaranteed relative loss across the budget range", result["box_loss_lower"])
        if s["status"] == "first_jump":
            print("First jump at", s["first_factor"], "on start", s["start"],
                  "with bit count", s["bits"], "and strict upper", s["strict_upper"],
                  "then bounds", s["jump_lower"], s["jump_upper"])
            if s["independent_factors"]:
                print("The other budgets may vary independently from their original",
                      "values up to the stated factor.")
    print("To use a finite loss at other scales, prove the budgets and weighted coverage.")



def report(supply, tests):
    trace, best, upper, witness = supply.search(tests)
    print("Individual tests (starts, capacity)", trace)
    if best:
        x, y, (_, g, d, h, e, available), left, right = best
        print("Incompatible starts", x, y)
        print("Required", d, "from", sorted(g), "and", e, "from", sorted(h))
        print("Joint upper bound on their sum", available)
        print("Excluding", x, left)
        print("Excluding", y, right)
    value = sum(witness.values())
    print("Total upper bound", upper, "verified lower bound", value)
    if value == upper:
        print("Exact maximum", upper)
    print("Positive weights", sorted(witness.items()))
    return trace, best, upper, witness



def check_crossing(s):
    """A common crossing of corrected position 62000, with two prescribed bits."""
    row = s.row
    blocks = defaultdict(set)
    for x in row.eligible:
        i = next(j for j, (z, n) in enumerate(row.paths[x])
                 if 2**j*z >= 62000*3**n) - 1
        assert i >= 0 and (i, row.paths[x][i]) in {(38, (29,17)), (40, (7,17))}
        blocks[i, x % 4].add(x)
    groups = {(i, r): frozenset(blocks[i, r]) for i in (38,40) for r in range(4)}
    for i, answer in ((38, [0,2089,1262,3592]), (40, [170,1709,1075,1883])):
        assert [s.rank(groups[i,r]) for r in range(4)] == answer
    both = {i: groups[i,1] | groups[i,3] for i in (38,40)}
    assert [s.rank(both[i]) for i in (38,40)] == [4556,3261]
    assert s.rank(both[38] | both[40]) == 7817
    for need, total in ((1630,7817), (1631,6439)):
        w = s.fill(sorted(both[38]))
        if need == 1630:
            v = s.fill(sorted(groups[40,1]) + sorted(groups[40,3]))
            v[58913] -= 79
            v[58919] = 79
        else:
            v = s.fill(sorted(groups[40,3]))
        w.update(v)
        s.check_allocation(w, [])
        for g in groups.values():
            assigned = sum(w.get(x, 0) for x in g)
            assert assigned == 0 or assigned >= need
        assert sum(w.values()) == total
    print("First crossing, maximum at 1630 is 7817 and at 1631 is 6439")


def audit_small_tree():
    """Check the search against exhaustive allocations on a small tree.

    The labels are actual Collatz labels. Capacities here are divided by 100
    and rounded down solely to keep this software test small.
    """
    row = Row(13, 5318, 6, coefficients=())
    row.cap = {u: value//100 for u, value in row.cap.items()}
    s = Supply(row)
    xs = sorted(row.eligible)
    assert len(xs) == 4 and all(s.rank(frozenset([x])) for x in xs)
    trials = []
    for masses in product(range(5), repeat=len(xs)):
        p = {x: m for x, m in zip(xs, masses) if m}
        if any(sum(p.get(x,0) for x in group) > row.cap[u]
               for u, group in row.groups.items()):
            continue
        costs = s.check_allocation(p, [(k,10**6) for k in range(3)])
        trials.append((p, costs))
    groups = [frozenset(x for i,x in enumerate(xs) if mask & (1 << i))
              for mask in range(16)]
    for g in groups:
        assert s.rank(g) == max(sum(p.get(x,0) for x in g) for p,_ in trials)
        if not g:
            continue
        for x in g:
            for k in range(3):
                assert s.minimum(x, k, g) == min(
                    cost[k,x] for p,cost in trials if x in p and p.keys() <= g)
    for a,b in product(groups, repeat=2):
        requests = [(a,1), (b,2)]
        for separate in (False,True):
            bound = s.price([], [requests]) if separate else s.price(requests)
            exact = max(sum(m*((2 if x in b else int(x in a)) if separate else
                               int(x in a)+2*int(x in b)) for x,m in p.items())
                        for p,_ in trials)
            assert bound == exact
    for l1,l2 in product((5,10,20,50,100),repeat=2):
        tests = [(1,F(l1)), (2,F(l2))]
        exact = max(sum(p.values()) for p,cost in trials if all(
            cost[k,x] <= limit for x in p for k,limit in tests))
        _,_,upper,witness = s.search(tests)
        assert sum(witness.values()) <= exact <= upper
    print("Small tree checked by enumeration, 512 price tests and 25 budget pairs")



def check_examples(s):
    check_crossing(s)
    for x in s.paths:
        cumulative = F(0)
        for i,(v,j) in enumerate(s.row.paths[x]):
            q = F(2**i, 3**j)
            assert cumulative == q-1+4*(q*v-x)
            cumulative += q
    tests = [(1,F(22)), (2,F(24))]
    first, second = tests
    allowed, _ = s.prune(s.paths, tests)
    assert allowed == s.prune(s.paths, [second])[0]
    assert len(allowed) == 34 and s.rank(allowed) == 7138
    branches = []
    for x, g, required in ((58913, {58913}, 113), (58919, {58919,59051}, 381)):
        g = frozenset(g)
        assert s.demands(x, allowed, [second])[g] == required
        # Independently cap all earlier denominators when testing this branch.
        def test_cost(m):
            total = F(0)
            for i, u in enumerate(s.paths[x][:-1]):
                v, j = u[1]
                ys = frozenset(z for z in s.row.groups[u] & allowed if (z-x) % 4 == 0)
                bound = s.row.upper(ys)[s.row.root]
                assert bound == s.rank(ys)
                total += F(2**i, 3**j * (min(bound,m) if ys <= g else bound))
            return total
        assert test_cost(required-1) > 24 >= test_cost(required)
        branches.append((g,1))
    assert s.price(branches) == 450
    assert s.price(branches + branches) == 900
    assert s.price([], [branches + branches]) == 450
    opp, need, before, after = s.sibling(57485, 1, 22, allowed, 40)
    assert opp == {58919,59051,59351,59435,59531}
    assert need == 178 and before > 22 >= after
    no_58919 = s.prune(allowed - {58919}, [second])[0]
    assert not (no_58919 & opp)
    assert (57485, 1, opp, 178, 0) in list(missing_suppliers(s, tests, [58919]))
    assert s.minimum(57485, 1, no_58919) == s.minimum(57485, 2, allowed)
    assert F('23.145') < s.minimum(57485, 2, allowed) < F('23.146')
    assert (58919, 1, frozenset({57485,57545,57677,57725,58913,59357,59369}), 37, 0
           ) in list(missing_suppliers(s, tests, [58913]))
    print("Start 57485 requires at least", need, "units from", sorted(opp))
    assert F('19.720') < s.minimum(57485, 1, allowed) < F('19.721')
    assert before > F('22.001') and after < F('21.998')
    # All 34 individual survivors can be positive without the shared budgets.
    lo, full = s.row.allocate(allowed, set(), 0)
    assert lo == 34 and sum(full.values()) == 7138 and min(full.values()) >= 1
    for cases, count, local, exact in (
        ([first], 47, 7817, 7817),
        ([second], 34, 7138, 6265),
        (tests, 34, 7138, 4556),
        ([(1,F(14))], 30, 7145, 7145),
        ([(2,F(27))], 39, 7138, 7138),
        ([(2,F('27.1'))], 39, 7138, 7138),
        ([(1,F(14)), (2,F(27))], 16, 4154, 4154),
        ([(1,F(14)), (2,F('27.1'))], 16, 4154, 4154),
    ):
        trace, best, upper, w = s.search(cases)
        assert trace[-1] == (count,local) and sum(w.values()) == upper == exact
        if second in cases:
            assert best[:2] == (58913,58919)
            assert (best[3][-1][1], best[4][-1][1]) == (
                (5755,6265) if len(cases) == 1 else (4556,4556))
        # Replay the particular order printed in the proof independently
        # of any alternative candidate used by search().
        check_set = s.prune(s.paths, cases)[0]
        if second in cases:
            check_set = s.prune(check_set - {58919}, cases)[0]
        if cases == [first]:
            order = sorted(check_set, key=lambda x: (x % 14, x))
        elif len(cases) == 1 and cases[0][0] == 2 and cases[0][1] >= 27:
            order = sorted(check_set, key=lambda x: (x % 7, x))
        else:
            def key(x):
                return -max(s.minimum(x, k, check_set)/b for k, b in cases), x
            order = sorted(check_set, key=key)
        stated = s.fill(order)
        s.check_allocation(stated, cases)
        assert sum(stated.values()) == exact
        costs = s.check_allocation(w, [(k,10**9) for k in range(4)])
        for k in range(3):
            diff = sum(m*(costs[k+1,x]-costs[k,x]) for x,m in w.items())
            assert s.split_cost(k, w.keys(), w.keys()) == diff
        print("Budgets", [(k,str(b)) for k,b in cases], "separate", local,
              "attained maximum", exact)
    for prefix in ([], [(1, F(14))]):
        assert (s.prune(s.paths, prefix + [(2, F(27))])[0]
                == s.prune(s.paths, prefix + [(2, F('27.1'))])[0])
    assert 27**20 < 14**20*2**19 < F('27.1')**20


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--test", nargs=2, action="append", metavar=("BITS", "BUDGET"))
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--compare", action="store_true",
                        help="compare each budget alone and look for lost suppliers")
    parser.add_argument("--json", action="store_true", help="include exact bounds and witnesses")
    parser.add_argument("--relax", metavar="FACTOR",
                        help="allow real masses and test for the first jump when all budgets grow")
    parser.add_argument("--group", nargs=3, type=int, metavar=("TIME", "VALUE", "ODDS"),
                        help="small complete positive inverse group, default 41 11 18")
    args = parser.parse_args()
    if args.check and (args.json or args.relax is not None):
        parser.error("--check cannot be combined with --json or --relax")
    try:
        relax = F(args.relax) if args.relax is not None else None
        if relax is not None and relax <= 1:
            raise ValueError("relaxation factor must exceed one")
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    if args.group:
        h, v, j = args.group
        if h <= 0 or v <= 0 or not 0 <= j <= h:
            parser.error("require TIME and VALUE positive, ODDS between zero and TIME")
        if args.check:
            parser.error("--check uses the paper's group and cannot take --group")
        try:
            row = Row(h, v, j, coefficients=())
        except AssertionError:
            parser.error("no positive inverse starts found for the specified group")
    else:
        row = Row(coefficients=())
    supply = Supply(row, integral=relax is None)
    if args.check:
        if not __debug__:
            parser.error("Run without -O for the checks")
        audit_small_tree()
        check_examples(supply)
    if args.test or not args.check:
        try:
            cases = [(int(k), F(b)) for k,b in (args.test or [(1,22), (2,24)])]
            if any(k < 0 or b <= 0 for k,b in cases):
                raise ValueError("bits must be nonnegative and budgets positive")
        except (ValueError, ZeroDivisionError) as error:
            parser.error(str(error))
        if args.compare or args.json or relax is not None:
            result = comparison(supply, cases, compare=args.compare, relax=relax)
            if args.json:
                print(json.dumps(result, default=str, indent=2))
            else:
                print_comparison(result)
        else:
            report(supply, cases)
