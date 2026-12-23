"""Integral allocations for the complete row (time 41, value 11, odd count 18).

Run with python3 -B mergers.py. Only the Python standard library is needed.
The finite comparison rule is a test case, not an assumption about arbitrary
Collatz orbits. A node is the pair (time, label), including the odd count.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations


def inverse_starts(time, value, count):
    if not 0 <= count <= time:
        return
    if time == 0:
        yield value
        return
    yield from inverse_starts(time-1, 2*value, count)
    if value % 3 == 2:
        yield from inverse_starts(time-1, (2*value-1)//3, count-1)


def trajectory(x, horizon):
    result = [(x, 0)]
    j = 0
    for _ in range(horizon):
        j += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
        result.append((x, j))
    return result


class Row:
    def __init__(self, horizon=41, value=11, count=18, coefficients=(7,13)):
        self.t = horizon
        self.root = (horizon, (value,count))
        starts = list(inverse_starts(horizon, value, count))
        self.paths = {x: trajectory(x,horizon) for x in starts}
        assert self.paths and len(starts) == len(self.paths)
        self.groups = defaultdict(set)
        self.parent = {}
        self.children = defaultdict(set)
        for x, path in self.paths.items():
            assert path[-1] == (value,count)
            for i, label in enumerate(path):
                u = i,label
                self.groups[u].add(x)
                if i:
                    child = i-1,path[i-1]
                    self.children[u].add(child)
                    self.parent[child] = u
        self.order = sorted(self.groups)
        self.cap = {u: max(0,625*sum(x % 3 == 2 for x in group)-216*len(group))
                    for u,group in self.groups.items()}
        self.eligible = {x for x,path in self.paths.items()
                         if all(self.cap[u] for u in enumerate(path))}
        self.coefficients = coefficients
        self.options = self.comparisons()

    def upper(self, allowed, ancestors=False):
        bounds = {}
        for u in self.order:
            if u[0]:
                bounds[u] = min(self.cap[u],sum(bounds[w] for w in self.children[u]))
            else:
                bounds[u] = self.cap[u] if u[1][0] in allowed else 0
        if ancestors:
            for u in reversed(self.order):
                if u in self.parent:
                    bounds[u] = min(bounds[u],bounds[self.parent[u]])
        return bounds

    def comparisons(self):
        gains = {x: [Fraction(2**i,3**(j+1)) if v%2 else 0
                     for i,(v,j) in enumerate(self.paths[x][:-1])] for x in self.eligible}
        def witnesses(x,y,a,b,c):
            signs = set(),set()
            for i in range(5,self.t):
                left = (gains[x][i],c*gains[y][i])
                right = (gains[a][i],c*gains[b][i])
                net = sum(left)-sum(right)
                if not net:
                    continue
                first, second, change = ((x,y),(a,b),left) if net>0 else ((a,b),(x,y),right)
                for z,w,motion in zip(first,second,change):
                    if 2*motion >= abs(net) and self.paths[z][i] != self.paths[w][i]:
                        signs[int(net<0)].add((i,self.paths[z][i]))
            return signs

        outcomes = defaultdict(dict)
        for c in self.coefficients:
            by_sum = defaultdict(list)
            for x,y in permutations(sorted(self.eligible),2):
                if x%2 == y%2:
                    by_sum[x%2,x+c*y].append((x,y))
            for cell in by_sum.values():
                for x,y in cell:
                    choices = []
                    for a,b in cell:
                        if len({self.paths[v][5][0] for v in (x,y,a,b)}) != 4:
                            continue
                        choices.append((a,b,witnesses(x,y,a,b,c)))
                    if choices:
                        outcomes[x,y][c] = choices
        return {xy:list(opts.values()) for xy,opts in outcomes.items()
                if len(opts)==len(self.coefficients)}

    def mates(self, allowed, available):
        # available=None omits the two sign conditions.
        def works(choice):
            a,b,signs = choice
            return a in allowed and b in allowed and (
                available is None or all(nodes & available for nodes in signs))

        return {(x,y) for (x,y),lists in self.options.items()
                if x in allowed and y in allowed and
                all(any(works(choice) for choice in choices) for choices in lists)}

    def prune(self, threshold, ancestors=False):
        allowed = set(self.eligible)
        while True:
            bounds = self.upper(allowed,ancestors)
            active = {u for u in bounds if bounds[u]>=threshold}
            mates = self.mates(allowed,active if threshold else None)
            keep = {x for x,y in mates}
            if keep == allowed:
                return keep,mates,active,bounds[self.root]
            allowed = keep


    def allocate(self, support, required, k):
        """Maximize root mass with positive leaves in support and k on required."""
        hi = self.upper(support)
        lo = {}
        for u in self.order:
            base = (sum(lo[v] for v in self.children[u]) if u[0]
                    else int(u[1][0] in support))
            lo[u] = max(base, k if u in required else 0)
            if lo[u] > hi[u]:
                return None
        mass = {self.root: hi[self.root]}
        for u in reversed(self.order):
            if u[0] == 0:
                continue
            spare = mass[u] - sum(lo[v] for v in self.children[u])
            for v in sorted(self.children[u]):
                extra = min(spare, hi[v] - lo[v])
                mass[v] = lo[v] + extra
                spare -= extra
            assert spare == 0
        return lo[self.root], {x: mass[0, (x,0)] for x in support}


def direct_mates(row, starts, sufficient):
    """Independently try each b and solve for a. Clear denominators by 3**18."""
    steps = range(5, 41)
    motion = {x: {i: 2**i * 3**(17-j) if v % 2 else 0
                  for i, (v,j) in enumerate(row.paths[x][:-1])}
              for x in starts}

    def replacement(x, y, c):
        for b in starts:
            a = x + c*(y-b)
            if a not in starts or x % 2 != b % 2 or a % 2 != b % 2:
                continue
            if len({row.paths[z][5][0] for z in (x,y,a,b)}) != 4:
                continue
            for s in (1, -1):
                side = ((x,a,1), (y,b,c)) if s == 1 else ((a,x,1), (b,y,c))
                for i in steps:
                    gap = sum(d*(motion[z][i]-motion[w][i]) for z,w,d in side)
                    if gap > 0 and any(row.paths[z][i] != row.paths[w][i]
                                       and 2*d*motion[z][i] >= gap
                                       and (i,row.paths[z][i]) in sufficient
                                       for z,w,d in side):
                        break
                else:
                    break
            else:
                return True
        return False

    return {(x,y) for x in starts for y in starts if x != y and x % 2 == y % 2
            and all(replacement(x,y,c) for c in (7,13))}


def one_group_exclusion(row):
    # Use only the raw capacities and the single containing group at time 35.
    f = (35, (25,15))
    assert (len(row.groups[f]), sum(z % 3 == 2 for z in row.groups[f]),
            row.cap[f]) == (53,19,427)
    below = {(i,row.paths[x][i]) for x in row.groups[f] for i in range(36)}
    sufficient = {u for u in row.groups if row.cap[u] >= 428} - below
    support = set(row.eligible)
    history = []
    while support:
        pairs = direct_mates(row, support, sufficient)
        assert pairs == row.mates(support, sufficient)
        history.append((len(support), len(pairs)))
        following = {x for x,y in pairs}
        assert following < support
        support = following
    assert history == [(64,155), (44,91), (38,44), (24,6), (6,0)]
    print("428 excluded with one containing group. (starts, mates)", history)


def verify_first_odd(row):
    parts = defaultdict(list)
    for x, path in row.paths.items():
        h = next(i for i,(z,j) in enumerate(path) if j == 1 and z % 2)
        parts[h,path[h][0]].append(x)
    assert Counter(map(len,parts.values())) == {1:322, 2:107, 3:30, 4:3}
    possible = set()
    for (h,v), members in parts.items():
        xs = sorted(members, reverse=True)
        dates = [j for j in range(h) if (v*2**h-2**j) % 3 == 0]
        assert xs == [(v*2**h-2**j)//3 for j in dates]
        for i,j in enumerate(dates):
            node = j+1,row.paths[xs[i]][j+1]
            assert row.groups[node] == set(xs[:i+1])
            if (i+1) % 3 == 0:
                assert row.cap[node] == 0
        k, r = divmod(len(xs), 3)
        last = {x for x in xs[3*k:] if x % 3 == 2}
        cap = row.cap[h,(v,1)]
        assert len(last) <= 1
        assert cap == (max(0,625-216*r-23*k) if last else 0)
        if cap:
            possible.update(last)
    assert len(possible) == 200 and row.eligible <= possible
    assert sorted(parts[7,1385], reverse=True) == [59093,59092,59088,59072]
    assert row.cap[7,(1385,1)] == 386 and 59072 not in row.eligible
    print("Before second odd departure, 233 favorable starts reduce to 200 candidates")


def verify_dates(row):
    starts = {57722,59351}
    assert starts <= row.eligible
    for i in (4,19):
        assert row.paths[57722][i] != row.paths[59351][i]
    caps = [[row.cap[i,row.paths[x][i]] for i in (4,19)] for x in sorted(starts)]
    assert caps == [[193,579],[409,193]]
    average = sum(min(409**2,u*v) for pair in caps for u in pair for v in pair)
    assert Fraction(average,4) == 197607
    assert sum(min(pair)**2 for pair in caps) == 74498
    assert all(193*len(group & starts) <= row.cap[u] for u,group in row.groups.items())
    print("Two dates, averaged bound 197607 and attained bound 74498")


def verify_row():
    row = Row()
    verify_first_odd(row)
    verify_dates(row)
    assert len(row.paths) == 638 and sum(x % 3 == 2 for x in row.paths) == 233
    assert len(row.eligible) == 64 and row.cap[row.root] == 7817
    print("threshold, containing groups, starts, ordered mates, root upper bound")
    for k, ancestors, expected in (
        (0, False, (46,197,7413)),
        (600, False, (43,114,7220)),
        (680, False, (43,107,7220)),
        (681, False, (0,0,0)),
        (600, True, (0,0,0)),
        (428, True, (0,0,0)),
        (427, True, (43,99,7220)),
    ):
        support, pairs, active, total = row.prune(k, ancestors)
        assert (len(support),len(pairs),total) == expected
        print(k, ancestors, *expected)
    one_group_exclusion(row)
    k = 427
    support, pairs, active, total = row.prune(k, ancestors=True)
    low, weights = row.allocate(support, active, k)
    assert (low, total) == (3437, 7220)
    assert weights and min(weights.values()) >= 1 and sum(weights.values()) == 7220
    # Recalculate every node directly from the leaves, including the inactive ones.
    mass = {u: sum(weights.get(x,0) for x in group) for u,group in row.groups.items()}
    assert all(mass[u] <= row.cap[u] for u in mass)
    sufficient = {u for u in mass if mass[u] >= k}
    assert sufficient == active
    # Check the containing-group formula and the joint path estimate on this
    # allocation. Using a smaller required set would only reduce the left side.
    local = row.upper(support)
    whole = row.upper(support, ancestors=True)
    charges = {u: Fraction(2**u[0], 3**u[1][1]) for u in mass if mass[u]}
    budget = max(sum(charges[u]/mass[u] for u in enumerate(row.paths[x]))
                 for x in support)
    occupied = {}
    for u in row.order:
        if mass[u]:
            occupied[u] = charges[u]+sum(occupied.get(v,0) for v in row.children[u])
    for u in occupied:
        x = next(iter(row.groups[u]))
        above = list(enumerate(row.paths[x]))[u[0]+1:]
        assert whole[u] == min([local[u]]+[row.cap[v] for v in above])
        inherited = sum(charges[v]/whole[v] for v in above)
        assert occupied[u] <= whole[u]*(budget-inherited)
    assert direct_mates(row, support, sufficient) == pairs
    assert {x for x,y in pairs} == support
    print("Common allocation at 427", sorted(weights.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    verify_row()
