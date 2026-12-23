"""Exact checks for Synchronized pairs and residue persistence (Python >= 3.9).

Run python3 -I -B certify.py. No packages, data files or network access.
Use --sample T X to inspect a finite cutoff, without assuming maximality.
All checks use integers or rational numbers. The output is a finite certificate.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import islice, product
from math import isqrt
import argparse
import json

P, Q34 = Q(3, 8), Q(17, 50)
# A, B, price of E, price of B, price of d, price of W, last small n
COSTS = {P: (9, 9, 36, 22, 2, 90, 18), Q34: (5, 2, 15, 11, 1, 80, 26)}


def check(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def lost(q, l):
    if q == P:
        return 8*l//3 + int(l != 0)
    if q != Q34:
        raise ValueError("choose 3/8 or 17/50")
    return (50*l+16)//17


def price_certificate(q):
    A, B, a, b, c, w, cutoff = COSTS[q]
    factor = Q(1, a)+(1-2*q)**2/b+q*q/c+(1-q)**2/w
    check(1/factor >= A+Q(B, cutoff+1), "tail", q)
    minima, cases = [], 0
    for n in range(cutoff+1):
        best = None
        for e in range(n+1):
            for r in range(n-e+1):
                for l in range(n-e-r+1):
                    j = n-e-r-l
                    d = 2*r+j+lost(q, l)
                    diff = a*e*e+b*r*r+c*d*d+w*j*j-A*n*n-B*n
                    best = diff if best is None else min(diff, best)
                    cases += 1
        check(best >= 0, n, q, best)
        minima.append(best)
    return factor, cases, minima


def root_upper(x):
    scale = 10**24
    u = Q(isqrt(int(x*scale**2))+1, scale)
    check((u-Q(1, scale))**2 <= x < u*u, "root", x)
    return u


def constants():
    y = Q(3, 2)+Q(1, 2**21)
    v = y**3
    d = (y+Q(32, 2**20))**3
    tail = Q(512, 262143)
    w = v*(tail+Q(1, 4096))**2
    alpha = Q(4, 8)+Q(22, 9)*v/64+Q(2, 9)*d+10*w-1
    beta = 5-(Q(15, 8)+11*v/64+d-1+80*w)
    check(alpha < Q(".379116") and beta > Q(".168408"), alpha, beta)
    # Separate the first run of length >= 9. Its cost is q, since it
    # already contributes to the count of multiples of four.
    rem = (1-root_upper(Q(1, 8))-(1-2*Q34)*root_upper(v/64)
           -Q34*root_upper(v/8**9)-(1-Q34)*root_upper(v)*tail)
    v64 = (y+Q(64, 2**20))**3
    check(rem > Q(".57053") and (rem/Q34)**2-v64+1 > Q(".44046"), rem)
    check(1-root_upper(Q(1, 8))-root_upper(v/64) > Q(".41680"))
    check(72*root_upper(v)/8**14 < Q("3.01e-11"))
    mass = Q(".06085")
    a = Q(1, 2)-alpha
    check(2*mass-Q(2, 9)*mass**2 < a and Q(9, 16)*a > Q(".06799"))
    check(mass**2 > Q(".00370"))
    check(alpha*Q("2.6377") < 1)
    for M, floor in [(3, ".83507"), (4, ".66840"), (5, ".56840"), (6, ".50174")]:
        check(beta+Q(2, M) > Q(floor))
    return alpha, beta, rem, (rem/Q34)**2-v64+1


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def label(x, t):
    b = 0
    for _ in range(t):
        b += x % 2
        x = step(x)
    return x, b


def runs(x, t):
    e = [0]
    for _ in range(t):
        if x % 2:
            e.append(0)
        else:
            e[-1] += 1
        x = step(x)
    return e


def simple(e):
    return (e[0] < 2 and len(e) >= 3 and
            all(v < 2*3**i for i, v in enumerate(e[1:])))


def shares(row, t):
    """Fixed denominators at all parity depths, by counting binary residues."""
    total, fav = Counter(), Counter()
    depth = max(row, default=0).bit_length()
    for y in row:
        for j in range(depth+1):
            key = j, y % (1 << j)
            total[key] += 1
            fav[key] += int(y % 3 == 2)
    out = {}
    for y in row:
        if y % 3 != 2:
            continue
        e = runs(y, t-1)
        if len(e) < 3:
            continue
        first = 2+e[0]+e[1]
        keys = [(j, y % (1 << j)) for j in range(first, depth+1)]
        out[y] = min((Q(fav[k], total[k]) for k in keys), default=Q(1))
    return out


def counts(t, x):
    return Counter(key for y in range(1, x+1)
                   for key in [label(y, t)] if key[0] > 2)


def square(u):
    return sum(a*a for a in u.values())


def peak(t, x):
    """Use C(U) <= U^2 beyond the returned upper limit."""
    trial = square(counts(t, x))
    check(trial, "empty trial")
    through = x**3//trial
    u = Counter()
    at, best, c = 1, 0, 0
    for y in range(1, through+1):
        key = label(y, t)
        if key[0] <= 2:
            continue
        c += 2*u[key]+1
        u[key] += 1
        if c*at**3 > best*y**3:
            at, best = y, c
    return at, best, through


def sample(t, x, q, h=8):
    """Check local inequalities, even if marks arrive or X is prescribed."""
    if not 3 <= h < t or t < 10 or x < 1 or q not in COSTS:
        raise ValueError("need t >= 10, x >= 1, 3 <= h < t and q in {3/8, 17/50}")
    u = counts(t, x)
    if not u:
        raise ValueError("no marked starts")
    C = square(u)
    Y = (3*x+1)//2
    high = Y+(1 << (h-3))
    lists = defaultdict(list)
    for y in range(1, high+1):
        z, b = label(y, t-1)
        if (z, b+1) in u:
            lists[z, b+1].append(y)
    earlier = counts(t-1, x//2)
    later = Counter()
    power = 6
    while power < t and (Y >> power):
        later.update(counts(t-1-power, Y >> power))
        power *= 3
    dist = Counter()
    detail = []
    A, B, a, b, c, w, _ = COSTS[q]
    for key, n in sorted(u.items()):
        z, j = key
        full = lists[key]
        row = [y for y in full if y <= Y]
        p = shares(row, t)
        e = earlier[key]
        r = sum(y % 4 == 0 for y in row)
        deep = sum(y % (1 << h) == 0 for y in row)
        cost = deep+later[z, j-1]
        double = bad = other = initial = 0
        passed = []
        for y in row:
            if y % 3 != 2:
                continue
            gap = runs(y, t-1)
            if gap[0] >= h:
                other += 1
                initial += 1
            elif len(gap) < 3 or max(gap[:2]) >= 2:
                double += 1
            elif p[y] < q or (q == Q34 and p[y] == q):
                bad += 1
            elif simple(gap):
                passed.append(y)
            else:
                other += 1
        g = len(passed)
        d = len(full)
        dx = sum(y <= x for y in full)
        check(n == e+double+bad+other+g and double+initial <= r, key)
        check(initial <= deep and other-initial <= cost-deep, key)
        check(d >= 2*double+lost(q, bad)+other+g, "charge", key)
        check(A*(n-g)**2+B*(n-g) <= a*e*e+b*r*r+c*(d-g)**2+w*cost**2, key)
        dist.update(m=n*g, s=g*g, support=n*n*int(bool(g)), inner=dx*dx,
                    d=d*d, E=e*e, R=r*r, W=cost*cost,
                    arrivals=(d*d-dx*dx)*int(step(z) <= 2))
        detail.append(dict(label=key, size=n, list=row, shares=sorted(p.items()),
                           passing=passed, counts=[e, double, bad, other, g]))
    dist["Cplus"] = square(counts(t, high))
    check(dist['d']-dist['inner'] <= dist['Cplus']-C+dist['arrivals'], "two heights")
    rhs = (A*C+B*sum(u.values())-a*dist['E']-b*dist['R']-w*dist['W']
           -c*(dist['Cplus']-C+dist['inner']+dist['arrivals']))
    check(2*A*dist['m']-(A+c-B)*dist['s'] >= rhs, "finite bound")
    return dict(t=t, X=x, Y=Y, Y_h=high, C=C, N=sum(u.values()), q=q, h=h, totals=dict(dist),
                finite_rhs=rhs, survives=all(label(z, t)[0] > 2 for z, _ in u),
                labels=detail)


def phases(A, signs):
    if not signs:
        yield 0
        return
    step_size = 3**(len(signs)-1)
    for k in range(A//step_size+1):
        for value in phases(A-step_size*k, signs[:-1]):
            yield (value+signs[-1]*k) % 3


def class_certificate():
    totals = []
    for rank in (1, 2, 3):
        mx = large = -10000
        last = cases = 0
        for signs in product((-1, 1), repeat=rank):
            for A in range(107):
                hist = [0, 0, 0]
                for n, color in enumerate(islice(phases(A, signs), 107), 1):
                    hist[color] += 1
                    diff = 54*max(hist)-19*n
                    mx = max(mx, diff)
                    if n >= 52:
                        large = max(large, diff)
                    if diff > 0:
                        last = max(last, n)
                    cases += 1
        totals.append((cases, mx, large, last))
    check(totals == [(11556, 35, -16, 34), (39408, 48, 0, 51), (80160, 48, 0, 51)])
    counts = [1]
    for i in range(1, 15):
        counts.append(counts[-1]+counts[i//3])
    check(counts[13:] == [47, 54])
    # Construct the sharp example in increasing order directly from the odd times.
    group = []
    for a2 in range(6):
        for a1 in range(17-3*a2):
            t1 = 2*(16-a1-3*a2)
            t2 = t1+2+2*a1
            y, rem = divmod((29 << 35)-3*(1 << t1)-(1 << t2), 9)
            check(rem == 0 and label(y, 35) == (29, 2))
            group.append(y)
    check(len(group) == len(set(group)) == 57 and group == sorted(group))
    for cutoff, expected in [(110714712320, (16, 17, 18)), (110714712404, (17, 18, 19))]:
        obs = Counter(y % 3 for y in group if y <= cutoff)
        check(tuple(obs[i] for i in range(3)) == expected)
    return totals


EXAMPLES = [
    (17, 67, 10, 9, [86, 87, 89], [], [86, 89]),
    (38, 4882, 62, 20, [7193, 7199, 7201, 7204, 7205, 7206, 7259, 7286,
                        7287, 7291, 7292, 7293, 7294, 7297, 7303, 7323],
     [2401, 2430, 2431], []),
]


def check_extension(t, x, z, b, D, E, good):
    n = t-1
    for j, limit, expected in [
            (b-1, (3*x+1)//2, D), (b, x//2, E)]:
        base = []
        for v in range(1, limit+1):
            value, k = label(v, n)
            r = k-j
            if r == 0 and value == z:
                base.append(v)
            if r > 0:
                check(not 2 <= 3**r*(z+1)-value <= 2**r, "extra", v, r)
        check(base == expected, "base list")
    p = shares(D, t)
    eligible = [v for v in p if simple(runs(v, n))]
    check([v for v in eligible if p[v] >= P] == good, "passing starts")
    check([v for v in eligible if p[v] > Q34] == good, "passing starts")
    if t == 38:
        check(eligible == [7193, 7199, 7259, 7286])
        check(all(p[v] == Q(1, 3) for v in eligible))
        check([v for v in p if p[v] > Q34] == [7205, 7292])
        for v, depth, size in zip(eligible, [3, 2, 2, 3], [3, 6, 6, 3]):
            cell = [u for u in D if (v-u) % (1 << depth) == 0]
            check(2+sum(runs(v, n)[:2]) == depth and len(cell) == size)
            check(3*sum(u % 3 == 2 for u in cell) == size)
        for v in (7205, 7292):
            e = runs(v, n)
            check(e[0]//2+sum((3**i)*(g//(2*3**i)) for i, g in enumerate(e[1:])) == 1)
            check(p[v] == 1)
    else:
        check([label(v, t) for v in (57, 59)] == [(10, 9)]*2)
        check(all(p[v] == 1 for v in good))
    return p


def descents():
    largest = 0
    for v in range(2, 2**20+1):
        x, steps = v, 0
        while x >= v and steps < 1000:
            x = step(x)
            steps += 1
        check(x < v, "no descent", v)
        largest = max(largest, steps)
    return largest


def adjacent_example():
    """Proposition 7.2, the full period and the marked interval at time 17."""
    t, x = 17, 67
    failures = marked = 0
    left = label(1, t)
    for v in range(1, (1 << t)+1):
        right = label(v+1, t)
        if left != right:
            failures += 1
            marked += int(v < x and left[0] > 2)
        left = right
    sizes = counts(t, x)
    twice_lower = 3*sum(sizes.values())-square(sizes)-2*int(label(x, t)[0] > 2)
    check((twice_lower, marked, failures) == (16, 10, 79967))
    return twice_lower//2, marked, failures


def certify():
    for q, count in [(P, 7315), (Q34, 27405)]:
        factor, checked, minima = price_certificate(q)
        check(count == checked)
        print("Price inequality", q, "factor", factor, "cases", checked, "minima", minima)
    print("Constants (exact)", *constants())
    print("Class bounds", class_certificate())
    for case in EXAMPLES:
        print("Extension", case[:4], check_extension(*case))
    check(peak(17, 67) == (67, 27, 11139))
    check([v for v in range(1, 103) if label(v, 16) == (4, 7)] == list(range(98, 103)))
    for h, plus, rhs in [(3, 52, (110, 40)), (8, 110, (-6, -18))]:
        for q, expected in zip((P, Q34), rhs):
            case = sample(17, 67, q, h)
            check((case['C'], case['N'], case['survives']) == (27, 15, False))
            check(case['totals'] == dict(m=17, s=13, support=27, inner=19, d=62,
                                         E=3, R=1, W=0, arrivals=25, Cplus=plus))
            check(case['finite_rhs'] == expected, h, q)
            print("Finite example", h, q, case["totals"], "rhs", case["finite_rhs"])
    print("Adjacent lower bound, marked failures, full-period failures", adjacent_example())
    limit = descents()
    check(limit == 183, "maximum first descent", limit)
    print("Maximum first descent time through 2^20", limit)
    print("All finite checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=int, nargs=2, metavar=("T", "X"))
    parser.add_argument("--threshold", choices=["3/8", "17/50"])
    parser.add_argument("--height", type=int, help="parameter h in Y_h, default 8")
    args = parser.parse_args()
    if args.sample:
        try:
            result = sample(*args.sample, Q(args.threshold or "3/8"),
                            8 if args.height is None else args.height)
        except ValueError as exc:
            parser.error(str(exc))
        print(json.dumps(result, default=str, indent=2))
    elif args.threshold or args.height is not None:
        parser.error("--threshold and --height require --sample")
    else:
        certify()
