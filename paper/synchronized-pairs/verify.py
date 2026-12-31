"""Finite audit for Synchronized pairs in the Collatz map. Python 3.9+.
Run with python3 -B verify.py. No third-party packages or output files.
All counts use exact arithmetic. Entropies are also checked in floating point.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, log, fsum, exp

import pairs as model
from mergers import inverse_starts


def advance(v):
    return (3 * v + 1) // 2 if v % 2 else v // 2


def label(v, t):
    j = 0
    for _ in range(t):
        j += v % 2
        v = advance(v)
    return v, j


def row_norm(counts):
    return sum(z * z for z in counts.values())


def constants():
    def sqrt_hi(q):
        m = 10**15
        return F(1 + isqrt(q.numerator * m * m // q.denominator), m)
    q, c = F(17, 50), F(501, 500)
    assert q*q*c**3 < F(1, 5)
    u = sqrt_hi(F(1, 8)) + q*sqrt_hi((3*c/2)**3)
    assert (u + (1-q)*F(3, 100))**2 + F(17, 1000)**2 < 1
    assert u < F(980049,10**6)
    assert 4*q**2*(c/2)**3 > F(24,100)**2
    assert F(99985,10**5)**2 + F(17,1000)**2 < 1
    assert F(980049,10**6)**2-F(24,1000) < F(968,1000)**2
    assert ((F(99985,10**5)-F(968,1000))/(1-q))**2 > F(23,10000)
    assert 2/F(6,5)-F(9,8)-F(167,100)**3/9 > F(24,1000)
    assert (5*c/3)**3 < 5
    assert (F(9,10000)-F(1,10000))/2 == F(4,10000)
    assert F(1,2)*8*2*(1-F(1,2)) == F(4,10000)*10**4
    assert F(24,1000)*F(16,33)**2 > F(564,100000)
    # The two thresholds in Corollary 11.2, with rational upper bounds on roots.
    rho = F(216,625)
    a_hi, b_hi = sqrt_hi(F(1,8)), sqrt_hi(F(27,8))
    assert ((1-a_hi)**2-rho**2*F(27,8))/(1-rho**2) > F('0.01679')
    assert 1-a_hi-rho*b_hi > 0
    assert (F('0.99')*(1-a_hi-rho*b_hi)/(1-rho))**2 > F('0.00030472')
    d = (rho-q)/(1-q)
    assert d == F(7,825)
    assert d*d*F(5,3)**3+(1-d*d)*F('0.00056') < F('0.0009')
    assert F('0.99')**2*F('0.0005201') == F('0.00050975001')
    assert F(9, 10000) - 5*F(1, 100000) - 2*F(1, 10000) == F(13, 20000)


def peak(t, trial):
    # A positive trial value gives a rigorous finite search range.
    ct = Counter(label(x, t) for x in range(1, trial+1))
    trial_c = sum(n*n for (v, j), n in ct.items() if v > 2)
    assert trial_c
    stop = trial**3 // trial_c
    counts = Counter()
    c = best = 0
    at = 1
    for x in range(1, stop+1):
        y, j = label(x, t)
        if y <= 2:
            continue
        c += 2 * counts[y, j] + 1
        counts[y, j] += 1
        if c * at**3 > best * x**3:
            at, best = x, c
    assert (stop+1)*best > at**3
    return at, best, stop


def parity_lists(paths, a, Y, horizon):
    """Compare the affine construction against full integer paths."""
    def code(indices):
        return sum((2**i)*(3**(len(indices)-1-m))
                   for m, i in enumerate(indices))

    observed = {}
    for b in range(a+3, Y+1, 3):
        for s in range(1, horizon+1):
            if paths[b][s] == paths[a][s]:
                observed[(b-a)//3] = s
                break
    generated = {}
    details = []
    for s in range(1, horizon+1):
        endpoint, j = paths[a][s]
        original = tuple(i for i in range(s) if paths[a][i][0] % 2)
        assert len(original) == j
        numerator = code(original)
        assert (2**s)*endpoint == (3**j)*a + numerator
        for other in combinations(range(s), j):
            if ((s-1) in other) == ((s-1) in original):
                continue
            d, remainder = divmod(numerator-code(other), 3**(j+1))
            if remainder or d <= 0 or a+3*d > Y:
                continue
            assert d not in generated
            assert other == tuple(i for i in range(s) if paths[a+3*d][i][0] % 2)
            generated[d] = s
            details.append((s, j, numerator, code(other), d))
    assert observed == generated
    return details


def audit(t, trial):
    X, C, stop = peak(t, trial)
    Y = (3*X + 1)//2
    Z = 501*Y//500
    paths = {}
    for x in range(1, Z+1):
        v, j = x, 0
        paths[x] = [(v, j)]
        for _ in range(t):
            j += v % 2
            v = advance(v)
            paths[x].append((v, j))
    marks = [v for v in paths if paths[v][-1][0] > 2]
    orig = [v for v in marks if v <= X]
    N = len(orig)
    A = sum(paths[v][-1][0] == 4 for v in orig)
    assert C == row_norm(Counter(paths[v][-1] for v in orig))
    good = {v for v in paths if v <= Y and v % 3 == 2}
    f = {v: F(int(v in good)) for v in paths}
    for i in range(t+1):
        groups = defaultdict(list)
        for v in paths:
            groups[paths[v][i]].append(v)
        for members in groups.values():
            amount = sum(f[v] for v in members)
            quota = max(0, 50*sum(v in good for v in members)-17*len(members))
            quota = F(quota, 33)
            assert quota <= amount
            if amount:
                for v in members:
                    f[v] *= quota / amount
            assert sum(f[v] for v in members) == quota
        if t == 72:
            if i == 3:
                assert f[293] == F(16,33)
            if i == 4:
                assert f[290] == F(16,33)
            if i == 5:
                assert groups[83,2] == [292,293,294] and not f[293]
            if i == 9:
                assert f[290] == F(5,11)
            if i == 15:
                assert f[299] == 1 and f[290] == F(5,11)
    active = sorted(v for v in marks if f[v])
    assert all((2*v-1)//3 in orig for v in active)
    pairs = {(x, y): f[x]*f[y] for x in active for y in active
             if paths[x][-1] == paths[y][-1]}
    R = sum(pairs.values(), F(0))
    diag = sum(f[x]**2 for x in active)
    direct = sum(F(max(0, 50*sum(v in good for v in vs)-17*len(vs)), 33)**2
                 for (value, j), vs in groups.items() if value > 2)
    assert R == direct
    n = Counter(paths[x][-1] for x in marks if x <= Y)
    g = Counter(paths[x][-1] for x in marks if x in good)
    high = sum(g[i]**2 for i in g if 625*g[i] > 216*n[i])
    assert high == {0: 1, 14: 20, 70: 0, 72: 9}[t]
    d = F(7,825)
    assert R <= d*d*row_norm(n)+(1-d*d)*high
    if t == 70:
        assert (X,N,C,A,R,stop) == (110,5,11,3,0,121000)
        assert g == {(4,41): 1, (5,41): 1} and all(n[i] == 3 for i in g)
    pop = model.Population(t, Y, Z)
    assert f == pop.f and paths == pop.paths
    residues = pop.residue_counts()
    unit = F(99,40900)
    assert residues["H"] == high
    assert residues["R_star"] == unit**2*sum(max(0,625*g[i]-216*n[i])**2 for i in n)
    assert residues["R_star"] <= residues["before_second_odd_upper"]
    if t == 70:
        assert residues["before_second_odd_upper"] == unit**2*334562
    assert model.peak(t, trial) == (X,C,stop)
    assert check_ledger(pop)["R"] == R
    check_peak(pop, X, C, N, A)
    assert R > F(9, 10000)*C or A*A > F(17, 1000)**2*C
    # Each pair is read at its first synchronized meeting.
    meetings = {}
    reciprocals = {}
    occupied = defaultdict(set)
    for x, y in pairs:
        a, b = sorted((x, y))
        h = next(i for i in range(t+1) if paths[x][i] == paths[y][i])
        meetings[x,y] = h
        occupied[a,h].add((b-a)//3)
        reciprocals[x,y] = sum((F(1,u) for u, _ in paths[a][:h] if u%2), F(0))
        assert reciprocals[x,y] >= F(3*(b-a), b)
        value, j = paths[a][h]
        centre = F((2**h)*value, 3**j)
        assert centre >= b and (b-a) % 3 == 0
        for v in (a, b):
            product = F(v)
            for u, _ in paths[v][:h]:
                if u % 2:
                    product *= F(3*u+1, 3*u)
            assert product == centre
    for off in (False, True):
        e = {(x, y): w for (x, y), w in pairs.items() if x != y or not off}
        mass = sum(e.values(), F(0))
        if not mass:
            continue
        anchors = Counter()
        for (x, y), w in e.items():
            anchors[min(x, y)] += w/mass
        H = -fsum(float(w/mass)*log(float(w/mass/anchors[min(x,y)]))
                  for (x, y), w in e.items())
        D = fsum(float(p)*log(float(N*p)) for p in anchors.values())
        L = -fsum(float(w/mass)*log(float(w)) for w in e.values())
        assert abs(H-log(float(mass/N))-D-L) < 1e-11
        if off:
            h_mass = Counter()
            for (x, y), w in e.items():
                h_mass[min(x,y), meetings[x,y]] += w/mass
            time_entropy = -fsum(float(p)*log(float(p/anchors[a]))
                                 for (a, h), p in h_mass.items())
            mean_log_lists = fsum(float(p)*log(len(occupied[a,h]))
                                   for (a,h), p in h_mass.items())
            S = sum(w*reciprocals[x,y] for (x,y), w in e.items()) / mass
            lhs = float(mass/N)*exp(D+L)
            rhs = min(2*exp(1)*Y*float(S)/9, 2*exp(time_entropy+mean_log_lists))
            assert lhs <= rhs + 1e-11
            if t == 72:
                assert abs(lhs-2) < 1e-11 and abs(rhs-2) < 1e-11
                assert occupied[290,15] == {3} and len(h_mass) == 1
    big = sum(w for (x, y), w in pairs.items()
              if w >= F(1, 100000) and (x == y or abs(x-y)*N*10000 > 3*C))
    if A*A <= F(17, 1000)**2*C:
        assert big > F(13, 20000)*C
    if t == 14:
        assert (X, N, C, A, R, diag) == (81, 29, 69, 6, F(8231,1089), F(14125,2178))
    if t == 72:
        assert (X, N, C, A, R, diag) == (199, 10, 28, 3, F(256,121), F(146,121))
        assert active == [290, 299] and f[290] == F(5,11) and f[299] == 1
        assert groups[8,42] == [290,291,292,293,294,299]
        assert paths[290][15] == paths[299][15] == (182,9)
        assert paths[290][14] != paths[299][14]
        assert min(Y-290, F(182*2**15,3**9)-290)//3 == 3
        detail = parity_lists(paths, 290, Y, 15)
        assert detail == [(9,4,574,331,1), (15,9,255706,78559,3)]
        print("Word checks (age, odd count, first numerator, second numerator, displacement)", detail)
    if t == 14:
        for a in sorted(good.intersection(marks)):
            parity_lists(paths, a, Y, t)
    print(f"t={t:2d}  checked through {stop:6d}  X={X:3d} N={N:2d} C={C:3d} "
          f"A={A:2d} R={R} diagonal={diag} distinct={R-diag}")


def check_powers():
    # Rational log enclosure from the atanh series with a geometric tail.
    def ln(x):
        z = (x-1)/(x+1)
        assert F(0) <= z < 1
        k = 24
        lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(k))
        return lo, lo+2*z**(2*k+1)/((2*k+1)*(1-z*z))

    l2, u2 = ln(F(2))
    l3, u3 = ln(F(3))
    low, high = F(63092975357, 10**11), F(63092975358, 10**11)
    assert low < l2/u3 <= u2/l3 < high
    # Binary entropy is decreasing above 1/2.
    def entropy(p, side):
        return (p*ln(1/p)[side]+(1-p)*ln(1/(1-p))[side]) / (l2 if side else u2)
    floor, ceil = F(949955527, 10**9), F(949955528, 10**9)
    assert floor < entropy(high, 0) < entropy(low, 1) < ceil < F(95, 100)
    for power, raw, improved in [(1150, 85750, 90754), (1185, 82425, 87429),
                                 (1228, 78340, 83344)]:
        s, xi = F(95, 100), F(power, 1000)
        assert 1-s*(xi-1) == F(raw, 100000)
        assert 1+s/ceil-s*xi > F(improved, 100000)


def check_shared_prices():
    # Three cells in three overlapping two-cell tests. Prices and cell masses
    # are enumerated in halves, allowing the fractional optimum 3/2.
    tests = ((0,1), (1,2), (0,2))
    vectors = list(product(range(3), repeat=3))
    for late in vectors:
        def feasible(w):
            return all(w[i]+w[j] <= 2*limit for (i,j),limit in zip(tests,late))

        def upper(lam):
            return sum(a*b for a,b in zip(lam, late)) + sum(
                max(0,2-sum(x for x,t in zip(lam,tests) if c in t)) for c in range(3))

        early = 1  # each cell
        avg = sum(late)  # twice the average, since pi is 1/2
        slack = [sum(lim == 2*early for lim,t in zip(late,tests) if i in t)
                 for i in range(3)]
        best = max(sum(w) for w in vectors if feasible(w))
        assert best == min(upper(lam) for lam in vectors)
        for w in vectors:
            if not feasible(w):
                continue
            first = sum(2*lim-w[i]-w[j] for (i,j),lim in zip(tests,late) if lim < 2)
            second = sum(s*(2-x) for x,s in zip(w,slack))
            assert 2*(avg-sum(w)) == first+second
        for z in vectors:
            if any(zz and lim == 2 for zz,lim in zip(z,late)):
                continue
            if all(sum(zz for zz,t in zip(z,tests) if i in t) <= slack[i]
                   for i in range(3)):
                assert best <= avg-sum(zz*(2-lim) for zz,lim in zip(z,late))
        if late == (1,1,1):
            assert best == 3
    print("Checked average, equality, savings and best bound for 27 overlapping systems")


def check_optimum():
    # With integer caps the proposed maximizing vector is integral.
    # Compare it with exhaustive enumeration, including ties and zero caps.
    checked = 0
    for limits in product(range(3), repeat=3):
        for widths in combinations_with_replacement(range(4),3):
            for costs in ((0,1,1), (1,2,4), (0,0,0)):
                caps = list(zip(limits, widths, costs))
                value, sol = model.optimal_prefix(caps)
                feasible = [z for z in product(*(range(u+1) for u in limits))
                            if all(sum(z[:i+1]) <= d for i,d in enumerate(widths))]
                assert tuple(sol) in feasible
                assert value == max(sum(c*x for c,x in zip(costs,z)) for z in feasible)
                checked += 1
    assert checked == 1620
    try:
        model.optimal_prefix([(2,2,2), (2,2,1)])
    except ValueError:
        pass
    else:
        raise AssertionError("The theorem assumes nondecreasing coefficients.")
    print(f"Checked {checked} cumulative optimization problems by enumeration")


def check_trade(pop):
    # Work with actual starts, including discarded candidates and tied times.
    pairs = list(pop.increasing())
    hist = {}
    for a in pop.S:
        stats = pop.outgoing(a)
        assert stats["active"] == bool(pop.f[a])
        assert stats["mass"] == sum(w for x,b,h,w in pairs if x == a)
        assert stats["mass"] <= stats["cumulative_bound"] <= stats["separate_bound"]
        if not stats["active"]:
            continue
        neg = pos = F(1)
        seen = assigned = F(0)
        history = hist[a] = {}
        for row in stats["mergers"]:
            h = row["time"]
            history[h] = row
            x = row["relative_excess"]
            assert x > -1
            neg *= 1+min(0,x)
            pos *= 1+max(0,x)
            assert neg == pop.weights[h][a] == row["weight"]
            group = pop.groups[h][pop.paths[a][h]]
            assert pos*neg == model.signed(group, pop.good)
            assert row["mass"] == sum(w for v,b,i,w in pairs if v == a and i == h)
            seen += row["partner_weight"]
            assigned += row["maximizing_weight"]
            assert max(seen,assigned) <= row["gap_bound"]
            assert max(row["partner_weight"],row["maximizing_weight"]) <= max(0,row["signed_excess"])
        assert neg == pop.f[a]
        for eps in (F(1,100), F(1,5), F(1,2)):
            n = sum(abs(row["relative_excess"]) >= eps for row in history.values())
            m = len(pop.groups[-1][pop.paths[a][-1]])
            cap = log(m/neg)/log(1+eps) + log(1/neg)/(-log(1-eps))
            assert n <= cap+1e-11

    # The entropy identity holds for any cardinality used for the uniform
    # reference. Here we use the size of S, including in fixed windows.
    for selected in (pairs, pairs[::2], [e for e in pairs if e[2] % 2]):
        if not selected:
            continue
        I = sum(w for a,b,h,w in selected)
        at, smaller, z = Counter(), Counter(), Counter()
        for a,b,h,w in selected:
            at[a,h] += w/I
            smaller[a] += w/I
            z[a,h] += pop.weights[h-1][b]
        N = len(pop.S)
        K = fsum(float(p)*log(N*p) for p in smaller.values())
        H = -fsum(float(p)*log(p/smaller[a]) for (a,h),p in at.items())
        loss = mean_log_z = cap = 0.0
        for (a,h),p in at.items():
            row = hist[a][h]
            assert z[a,h]*row["coefficient"] == I*p
            loss -= float(p)*log(row["coefficient"])
            mean_log_z += float(p)*log(z[a,h])
            cap += float(p)*log(min(row["signed_excess"],row["gap_bound"]))
        assert abs(log(I/N)+K+loss-H-mean_log_z) < 1e-11
        assert mean_log_z <= cap+1e-11
        # Restrict to the same sampled pairs when counting losses at each time.
        # This checks the upper bound on each term in Corollary 4.4.
        for eps in (F(1,100), F(1,5), F(1,2)):
            mean_count = sum(p * sum(1 if i < h else 2
                                     for i,row in hist[a].items()
                                     if row["relative_excess"] <= -eps)
                             for (a,h),p in at.items())
            loss_bound = -float(mean_count)*log(1-eps)
            assert loss + 1e-11 >= loss_bound
            assert log(I/N) <= -K+H+cap-loss_bound+1e-11


def check_one_gap():
    pop = model.Population(26,1268,1268)
    check_trade(pop)
    result = pop.outgoing(1265)
    assert pop.meeting(1265,1268) == 10
    assert pop.f[1268] == F(47,99)
    assert result["mass"] == F(4418,9801)
    assert result["cumulative_bound"] == F(94,99)
    assert result["separate_bound"] == F(13724,9801)
    events = result["mergers"]
    assert [(e["time"], e["size"], e["favorable"], e["signed_excess"], e["weight"])
            for e in events] == [(7,3,1,F(-1,33),F(32,33)), (10,2,1,F(16,33),F(32,33)),
                                 (13,3,1,F(-1,33),F(94,99)), (18,9,4,F(47,33),F(94,99))]
    assert [e["relative_excess"] for e in events] == [F(-1,33),F(1,2),F(-1,48),F(1)]
    assert events[1]["coefficient"] == F(2209,2376)
    assert events[3]["coefficient"] == F(94,99)
    assert [e["maximizing_weight"] for e in events] == [0,0,0,1]
    assert max(v for v in pop.groups[18][pop.paths[1265][18]]
               if pop.paths[v][17] != pop.paths[1265][17]) < 1265
    print("t=26  start 1265  separate 13724/9801  cumulative 94/99  observed 4418/9801")



def check_ledger(pop):
    check_trade(pop)
    counted = pop.ledger()
    assert counted["R"] == len(pop.S)+counted["positive"]-counted["cancelled"]
    direct = {(a,b): w for a in pop.S for b in pop.S if a < b
              if (w := pop.f[a]*pop.f[b]) and pop.paths[a][-1] == pop.paths[b][-1]}
    assert counted["increasing"] == sum(direct.values())
    by_row = defaultdict(list)
    for a, b, h, w in pop.increasing():
        assert direct.pop((a,b)) == w
        assert h and pop.paths[a][h-1] != pop.paths[b][h-1]
        assert pop.paths[a][h] == pop.paths[b][h]
        assert (b-a) % 3 == 0
        by_row[b].append((a, h, w))
    assert not direct
    # A terminal rectangle attains the cost on all pairs. Each earlier
    # group must still dominate the final allocation on its own members.
    terminal_cost = F(0)
    for age, groups in enumerate(pop.groups):
        for vs in groups.values():
            if vs[0] not in pop.marks:
                continue
            cost = max(0, model.signed(vs, pop.good))
            assert sum(pop.f[v] for v in vs) <= cost
            if age == pop.t:
                terminal_cost += cost**2
    assert terminal_cost == counted["R"]
    for b, entries in by_row.items():
        row = pop.incoming(b)
        assert row["mass"] == sum(w for _,_,w in entries)
        for candidate in row["candidate_dates"]:
            h = candidate["h"]
            others = [a for a in pop.groups[h][pop.paths[b][h]]
                      if pop.paths[a][h-1] != pop.paths[b][h-1]]
            assert candidate["starts"] == [a for a in others if a < b and a in pop.S]
            assert candidate["mass"] == sum(w for _,k,w in entries if k == h)
            raw = max(0, model.signed(others,pop.good))
            assert candidate["mass"] <= candidate["pre_contact_upper"] <= pop.weights[h-1][b]*raw
        # Re-test the rank argument after changing both support and weights.
        for family in (entries, entries[::2], [(a,h,F(1)) for a,h,_ in entries]):
            at, gaps = Counter(), Counter()
            for a, h, w in family:
                at[h] += w
                gaps[h] = max(gaps[h], (b-a)//3)
            total = F(0)
            for h in sorted(at, key=gaps.get):
                total += at[h]
                assert total <= gaps[h]
            assert total**2 <= 2*max(at.values())*sum(gaps.values())
    return counted


def check_peak(pop, X, C, N, A):
    t, Z = pop.t, pop.Z
    metrics = pop.successor(X)
    next_labels = {x: label(x,t+1) for x in range(1,X+1) if label(x,t+1)[0] > 2}
    assert metrics["next_C"] == row_norm(Counter(next_labels.values()))
    new_pairs = sum(z == w and pop.paths[x][-1] != pop.paths[y][-1]
                    for x,z in next_labels.items() for y,w in next_labels.items())
    assert new_pairs == metrics["B_plus"]
    assert metrics["next_C"] == C-metrics["D4"]+new_pairs
    assert metrics["D4"] <= A*A and 0 <= metrics["theta_squared"] <= 1
    if A*A <= F(17,1000)**2*C and metrics["theta_squared"] <= F(81,100):
        assert pop.ledger()["R"] > F(23,10000)*C
    boundary = sum(x != y and pop.meeting(x,y) == t for x in pop.S for y in pop.S)
    assert boundary == pop.boundary()
    for j in range(t+1):
        singles = pop.singles(j)
        e = boundary if j == t else 0
        assert singles[1]+singles[2] >= 2*N-F(9,8)*C-F(Z,X)**3*C/9-A-e
    diag = sum(pop.f[v]**2 for v in pop.S
               if len(pop.good.intersection(pop.groups[-1][pop.paths[v][-1]])) == 1)
    assert diag == singles[1]+F(16,33)**2*singles[2]
    if t == 14:
        assert metrics == dict(e_squared=5, n_squared=143, cross=18,
                              theta_squared=F(324,715), D4=26, next_C=43, B_plus=0)
    # Follow past t if needed. Check first crossings against brute-force pairs.
    for n, Q in ((4,2), (8,3), ((3*pop.Y-1).bit_length(), 4)):
        costs = pop.crossings(n,Q)
        removed, hit = {}, {}
        for x in pop.marks:
            k = next((i for i in range(1,n+1) if 2**i >= Q*3**label(x,i)[1]), None)
            if k is not None:
                removed[x] = k
            hit[x] = label(x, t+n)[0] <= 2
        assert dict(Counter(removed.values())) == costs["first_by_age"]
        same = [(x,y) for x in pop.marks for y in pop.marks if label(x,t) == label(y,t)]
        assert sum(x in removed or y in removed for x,y in same) == costs["pairs_touching_removed"]
        assert sum(hit[x] and hit[y] for x,y in same) == costs["boundary_energy"]
        if (t,n,Q) == (14,4,2):
            assert costs["pairs_touching_removed"] == 99 and costs["boundary_energy"] == 70
        for i in range(1,n+1):
            selected = [x for x in removed if removed[x] == i and not hit[x]]
            targets = [label(x,i) for x in selected]
            assert len({j for _, j in targets}) <= 1
            assert max(Counter(targets).values(), default=0) <= 1+i*Q
            assert all(y <= F(Z,Q)+F(i,3) and label(y,t)[0] > 2 for y,_ in targets)
            sources = Counter(pop.paths[x][-1] for x in selected)
            assert row_norm(sources) <= (1+i*Q)**2*C*((F(Z,Q)+F(i,3))/X)**3


def duration_seed(x):
    """The first even value on the positive orbit of an odd input."""
    if x % 2 == 0:
        return False
    while x % 2:
        x = advance(x)
    return x % 4 == 2


def check_positive_rows():
    """Appendix C. Build each list by one-step inverse enumeration."""
    signs = ((-1, -2, 0, 2, 1, 0), (-1, 1, 0, -1, 1, 0),
             (2, 1, 0, -1, -2, 0))
    allowed = ((3, 4), (2, 5), (0, 1))
    checked = inputs = transitions = 0
    for z in range(1, 65):
        rows = defaultdict(set)
        rows[0, 0].add(z)
        for n in range(16):
            for r in range(n + 1):
                for y in rows[n, r]:
                    rows[n + 1, r].add(2 * y)
                    if y % 3 == 2:
                        rows[n + 1, r + 1].add((2 * y - 1) // 3)
        if z == 19:
            example = [rows[n, 5] for n in range(9, 16)]
            assert [len(s) for s in example] == [1, 2, 3, 5, 7, 10, 15]
            assert [sum(x % 3 == 2 for x in s) for s in example] == [0, 0, 1, 2, 2, 4, 5]
            assert example[0] == {39}
            assert example[3] == {312, 314, 315, 316, 317}
            assert {x for x in example[3] if duration_seed(x)} == {315}
            assert advance(315) == 473
        seeds = {k: {x for x in s if duration_seed(x)} for k, s in rows.items()}
        for r in range(1, 16):
            if 3**r <= 4 * z:
                continue
            for n in range(r, 16):
                s = rows[n, r]
                odd = sum(x % 2 for x in s)
                assert odd == len(s) - len(rows[n - 1, r])
                assert len(rows[n + 1, r]) >= 2 * odd
                assert len(seeds[n, r]) == odd - sum(x % 2 for x in rows[n - 1, r])
                members = []
                bias = 0
                for m in range(n + 1):
                    for a in seeds.get((n - m, r), ()):
                        bias += signs[a % 3][m % 6]
                        b = [a, 2 * a + 1]
                        for j in range(m + 1):
                            members.append(b[j] << (m - j))
                            b.append(4 * b[j] + 1)
                assert len(members) == len(s) and set(members) == s
                assert bias == 3 * sum(x % 3 == 2 for x in s) - len(s)
                checked += 1
                inputs += len(s)
                if 3**(r - 1) <= 4 * z:
                    continue
                parents = []
                for length in range(1, n + 1):
                    for a in seeds.get((n - length, r - 1), ()):
                        num = (3 * a + 1 + length % 2) * 2**length - 7
                        assert (num % 9 == 0) == (length % 6 in allowed[a % 3])
                        if num % 9 == 0:
                            parents.append(num // 9)
                assert len(parents) == len(seeds[n, r]) and set(parents) == seeds[n, r]
                transitions += len(parents)
    print("Appendix C, lists, members, seed transitions", checked, inputs, transitions)


def check_shifted_examples():
    """Extra checks on complete lists, local omissions and the age-20 suppliers."""
    for w, t, r, z, offsets in (
        (687518367, 30, 19, 744197618, (-461, 179, 243)),
        (21883483, 26, 18, 126333695, (255, 319, 383)),
    ):
        assert label(w, t) == (z, r)
        for d in offsets:
            num = 243 * w + d
            assert num % 32 == 0 and num // 32 % 2 == 1
            assert label(num // 32, t - 5) == (z, r - 5)

    w = 79228162514264337595731348583
    assert label(w, 403) == label(w - 6, 403) == (27506, 203)
    assert label(w, 46) != label(w - 6, 46)
    assert label(w, 47) == label(w - 6, 47) == (12878489246949316749973089077, 28)
    factors = [F(3**label(w, h)[1], 2**h) for h in range(18)]
    assert all(1 <= x <= F(81, 2) for x in factors[:15])
    assert min(factors[15:17]) > F(81, 2) > factors[17] == F(4782969, 131072)
    v, r = label(w, 17)
    assert r == 14 and label(v, 386) == (27506, 189)

    # (odd supplier, local rank, cell endpoint, cell rank)
    for n, exponent, suppliers in (
        (7, 6, [(43563, 4, 27568, 9), (8571, 5, 16274, 10)]),
        (2, 9, [(36757, 1, 27568, 9), (3591, 2, 8081, 10)]),
        (1, 10, [(10849, 1, 16274, 10), (5387, 1, 8081, 10)]),
    ):
        step = 2**n * 3**exponent
        for a, j, v, k in suppliers:
            assert a % 2 and k + 1 - j == exponent
            assert label(a, n) == (v, j)
            assert label(a + step, n) == (v + 3**(k + 1), j)
    print("Shifted examples, two triples, return at 17, merger at 47, six suppliers")


def check_sixth_image_cap():
    """Lower requirements on a scalar cap, even with just fourteen image charges."""
    charges = {512, 540, 544, 604, 608, 648, 672, 677, 684, 728, 755, 761, 812, 912}
    assert all(128 * 12 <= 3 * i < 256 * 12 for i in charges)
    end = 12 * 900
    lower = [0] * 12 + [1] * (end - 11)
    for sweep in range(1, 106):
        for i in range(24, end + 1):
            even, image = lower[i // 2], lower[min(end, 3 * i // 2)]
            charge = 130 if i in charges else 0
            odd = max(1, min(image, (34 * image + charge) // 100))
            lower[i] = max(lower[i - 1], even + odd)
        if sweep == 104:
            assert lower[128] == 5
    assert (lower[64], lower[192], lower[128]) == (3, 9, 6)
    print("Fourteen image charges force a cap of at least six at 32/3")


def check_record_examples():
    """W4825 and W4837–W4841. Exact examples and conditional word arithmetic."""
    # At 43 and 44 the two signs switch in opposite directions.
    def complete(t, i, j):
        z, r = label(14369371, t)
        stack = [(z, t + i, r - j)]
        out = set()
        while stack:
            v, d, h = stack.pop()
            if h < 0 or h > d:
                continue
            if d == 0:
                assert label(v, t + i) == (z, r - j)
                out.add(v)
                continue
            if d > h:
                stack.append((2 * v, d - 1, h))
            if h and v % 3 == 2:
                stack.append(((2 * v - 1) // 3, d - 1, h - 1))
        return out

    for i, j, before, after, new_sources, new_images in (
        (6, -2, (3, 2, 5), (3, 2, 6), set(), {153273321}),
        (-2, 4, (5, 2, 6), (6, 3, 7), {290979823}, {436469735}),
    ):
        rows = []
        for t in (36, 43, 44, 48):
            a, b = complete(t, i, j), complete(t, i - 1, j + 1)
            good = {advance(x) for x in a if x % 2}
            assert good == {x for x in b if x % 3 == 2}
            assert (len(a), len(good), len(b)) == (before if t < 44 else after)
            rows.append((a, b))
        assert rows[0] == rows[1] and rows[2] == rows[3]
        assert rows[0][0] | new_sources == rows[-1][0]
        assert rows[0][1] | new_images == rows[-1][1]
    assert label(14369371, 181)[0] == 1
    assert all(3**label(w, 8)[1] == 243 for w in (39, 219))

    # Each of two excluded destinations forces a selected arrival at height 6.
    # Representatives need not themselves be odd. Choose an actual selected lift.
    for r, digits, first in ((1888, "243111", 10607), (1090, "513111", 6127)):
        n = next(n for n in range(32) if (r + 2187 * n) % 32 == 27)
        v = r + 2187 * n
        assert duration_seed(v)
        for d in map(int, digits):
            num = (3 * v + 1 + d % 2) * 2**d - 7
            assert num % 9 == 0
            v = num // 9
            assert duration_seed(v)
        assert v == first + 3 * 4096 * n
        assert F(2187, 2048) * F(4096, 729) == 6

    # Check every remaining strict short word on a positive integer lift.
    # 2^d v = 3^k w + b.  The first d parity bits depend only on w modulo 2^d.
    records = (
        ("1211132", 2519, 1691, 1807),
        ("121113211132", 945941, 67227, 68146),
        ("121121212132", 978773, 213595, 216511),
        ("121122112132", 1040981, 270171, 273859),
        ("121211113132", 869045, 317691, 322027),
        ("121211131132", 896693, 109819, 111319),
        ("121211212132", 1048757, 15099, 15307),
        ("121212112132", 1110965, 71675, 72655),
    )
    for digits, b, r, s in records:
        k, d = len(digits), sum(map(int, digits))
        assert 2**d < 3**k < 2**(d + 1)
        assert r % 32 == 27 and s % 27 == 25 and digits.endswith("132")
        assert 2**d * s == 3**k * r + b
        assert label(r, d) == (3 * s + 1, k + 1)
        n = (27 - s) * pow(3**k, -1, 32) % 32
        v = s + n * 3**k
        a = v
        assert duration_seed(a)
        for h in map(int, reversed(digits)):
            num = (3 * a + 1 + h % 2) * 2**h - 7
            assert num % 9 == 0
            a = num // 9
            assert duration_seed(a)
        assert a == r + n * 2**d
        assert label(a, d + 1) == (advance(v), k + 1)
        assert F(b, 3**k - 2**d) <= F(1110965, 7153)
    print("Two sign reversals at 44, two arrivals at 6, eight strict short words")


def check_window():
    pop = model.Population(32,2017,2017)
    assert 182*2**32//3**18 == 2017
    assert check_ledger(pop)["R"] == F(138295,1089)
    left, right = (1931,1934), (1979,2003)

    def score(x,k):
        group = pop.groups[k][pop.paths[x][k]]
        return max(0, 50*sum(y % 3 == 2 for y in group)-17*len(group))

    assert len({pop.paths[x][4] for x in left+right}) == 4
    for x in left+right:
        assert [score(x,k) for k in (2,3,4)] == [33,33,16 if x == 2003 else 33]
        assert pop.paths[x][26] == ((47,13) if x in left else (143,14))
        assert score(x,26) == (30 if x in left else 32)
        assert pop.paths[x][32] == (182,18)
    assert all(pop.meeting(x,y) == 32 for x in left for y in right)
    assert F(66*49,30*32) == F(539,160)
    assert pop.boundary() == 56
    assert label(1814,32)[0] == 20 and label(20,6)[0] == 1
    row = pop.incoming(1814)
    caps = [r["pre_contact_upper"] for r in row["candidate_dates"]]
    assert caps == [F(80,363),F(160,363),F(144,121)]
    assert row["candidate_dates"][-1]["starts"] == [1709,1721,1727,1739]
    assert not pop.f[1709]
    assert row["mass"] == F(641144,609961)
    assert [(r["h"], r["starts"], r["max_gap"]) for r in row["dates"]] == [
        (16,[1802,1805],4), (25,[1754,1757,1769],20), (28,[1721,1727,1739],31)]
    caps = row["interval_uppers_by_age"]
    assert all(a >= b >= row["mass_squared"] for a,b in zip(caps,caps[1:]))
    assert [round(1000*v) for v in caps[::8]] == [52372,11126,6676,5268,2597]
    assert round(1000*row["rank_upper_on_square"]) == 74329
    assert round(1000*row["mass_squared"]) == 1105
    assert not pop.incoming(1)["mass"]
    print("t=32  fixed Y=Z=2017  cover ratio 539/160  three incoming dates at 1814")


def check_replacement_rows():
    """Compare the first meeting of fixed starts with a change of witnesses."""
    def row(x, y, t, deadline, terminal, total):
        a, p = label(x, t)
        b, r = label(y, t)
        assert p <= r
        right = set(inverse_starts(deadline-t, terminal, total-r))
        slope = 3**(r-p)
        candidates = ((z, b+slope*(z-a))
                      for z in inverse_starts(deadline-t, terminal, total-p))
        return {(u, v) for u, v in candidates if v in right}

    assert label(132, 10) == label(134, 10) == (11, 4)
    assert row(132, 134, 2, 10, 11, 4) == {(33, 101)}
    after = row(132, 134, 3, 10, 11, 4)
    assert after == {(49, 149), (50, 152)}
    assert (advance(33), advance(101)) == (50, 152)
    assert {pair for pair in after if pair[0] % 3 == 2} == {(50, 152)}

    x, y = 22272, 23361
    assert label(x, 19) == label(y, 19) == (11, 5)
    assert min(i for i in range(20) if label(x, i) == label(y, i)) == 19
    assert (label(x, 8), label(y, 8)) == ((87, 0), (2464, 3))
    assert (label(x, 9), label(y, 9)) == ((131, 1), (1232, 3))
    after = row(x, y, 9, 19, 11, 5)
    assert after == {(131, 1232), (133, 1250)}
    assert {pair for pair in after if pair[0] % 3 == 2} == {(131, 1232)}

    # Change once, preserving the two rank counts at date nine.
    meetings = []
    a, b, p, r = 133, 1250, 1, 3
    for i in range(9, 20):
        if (a, p) == (b, r):
            meetings.append((i, a))
        if i == 19:
            assert (a, p) == (b, r) == (11, 5)
            break
        p, r = p+a%2, r+b%2
        a, b = advance(a), advance(b)
    assert meetings[0] == (17, 44)
    print("t=19  fixed pair first meets at 19, one replacement gives 17")


def check_boundaries():
    # No peak claim. The extension contains a marked residue-two integer.
    pop = model.Population(8,1002,1004)
    assert 1004 in pop.marks and 1004 not in pop.good and not pop.f[1004]
    assert check_ledger(pop)["R"] == F(40115,363)
    assert pop.boundary() == 30
    metrics = pop.successor(668)
    direct = Counter(label(x,9) for x in range(1,669))
    assert metrics["next_C"] == sum(n*n for (v,_),n in direct.items() if v > 2)
    assert (metrics["B_plus"],metrics["D4"]) == (256,37)
    for trial, limit in [(1,500), (81,100)]:
        try:
            model.peak(14,trial,limit)
        except ValueError:
            continue
        raise AssertionError("A missing mark or an insufficient scan must prevent certification.")


def check_original_cell():
    # A fixed cutoff, away from the peak. Dropping 513 changes both tests.
    for cutoff, n, c, size in [(630, 395, 2137, 8), (315, 152, 480, 6)]:
        groups = Counter(label(x, 20) for x in range(1, cutoff+1))
        marked = {key: k for key, k in groups.items() if key[0] > 2}
        assert (sum(marked.values()), row_norm(marked), groups[20, 10]) == (n, c, size)
    assert peak(20, 27)[:2] == (63, 17) and label(20, 20)[0] == 1
    images = [y for y in range(1, 946) if label(y, 19) == (20, 9)]
    assert images == [456, 458, 460, 461, 465, 472, 473, 474, 476, 477, 507, 513]
    assert advance(315) == 473
    gaps = [0]
    v = 473
    for _ in range(19):
        if v % 2:
            gaps.append(0)
        else:
            gaps[-1] += 1
        v = advance(v)
    assert gaps == [0, 1, 0, 5, 1, 0, 2, 0, 1, 0]
    cell = [y for y in images if (y-473) % 8 == 0]
    assert cell == [465, 473, 513] and [y % 3 for y in cell] == [0, 2, 0]
    assert [min(j for j in range(20) if label(y, j) == label(473, j))
            for y in (465, 513)] == [15, 19]
    assert [y for y in cell if y <= 473 and (y-473) % 16 == 0] == [473]
    print("t=20  fixed X=630  first cell at 473 has frequency 1/3, truncated 1/2")


def check_offsets():
    # Include true two-cycle endpoints here, even though these are unmarked.
    pop = model.Population(22,150,150)
    seen_periodic = seen_unique = False
    for (z,_), vs in pop.groups[-1].items():
        if len(vs) < 2:
            continue
        b = max(vs)
        reps = {pop.meeting(a,b): a for a in vs if a != b}
        positions = defaultdict(list)
        for v,h in [(b, pop.t+1)] + [(v,h) for h,v in reps.items()]:
            for i, (x,j) in enumerate(pop.paths[v][:h]):
                positions[x].append((i,j))
        period = next((d for d in range(1,pop.t+1) if label(z,d)[0] == z), None)
        for occurrences in positions.values():
            assert len(occurrences) <= (1+pop.t//period if period else 1)
            for (i,j), (k,m) in combinations(sorted(occurrences),2):
                assert i < k and label(z,k-i) == (z,m-j)
                seen_periodic = True
        seen_unique |= period is None
    assert seen_periodic and seen_unique



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    constants()
    check_powers()
    check_optimum()
    check_shared_prices()
    check_one_gap()
    check_positive_rows()
    check_shifted_examples()
    check_sixth_image_cap()
    check_record_examples()
    check_window()
    check_replacement_rows()
    check_boundaries()
    check_original_cell()
    check_offsets()
    for deadline, candidate in [(0, 4), (14, 81), (70, 110), (72, 199)]:
        audit(deadline, candidate)
