"""Finite checks for the joint comparison in Synchronized pairs in the Collatz map.

Run python3 -B framework.py in the directory containing pairs.py and certify.py.
All sums and comparisons use rational arithmetic. Only finite data are checked.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import json

import certify
from pairs import Population, optimal_prefix, signed

check = certify.check


def budget(pop, selected, a):
    """Maximal first-meeting bound with and without restricting eligible partners."""
    rows, restricted = [], []
    own = pop.paths[a]
    for k in range(1, pop.t+1):
        group = pop.groups[k][own[k]]
        others = [b for b in group if pop.paths[b][k-1] != own[k-1]]
        cap = max(F(0), signed(others, pop.good))
        eligible = sum(b > a and b in selected for b in others)
        end, odd = own[k]
        correction = F((1 << k)*end, 3**odd)-a
        d = min(pop.Y-a, correction)//3
        coef = pop.f[a]**2/pop.weights[k-1][a]
        rows.append((cap, d, coef))
        restricted.append((min(eligible, cap), d, coef))
    return optimal_prefix(rows)[0], optimal_prefix(restricted)[0]


def off_diagonal(mass):
    k = int(mass)
    return k*(2*mass-k-1)


def subtree_cap(pop, leaves):
    """Maximum mass on the selected leaves under all original quota bounds."""
    def charge(node):
        return max(F(0), signed(node, pop.good))

    mass = {pop.paths[v][0]: F(1) for v in leaves}
    for j in range(1, pop.t+1):
        next_mass = Counter()
        for key, value in mass.items():
            representative = pop.groups[j-1][key][0]
            next_mass[pop.paths[representative][j]] += value
        mass = {key: min(value, charge(pop.groups[j][key]))
                for key, value in next_mass.items()}
    return sum(mass.values(), F(0))


def joint(t, x, q=certify.P, twelve=False):
    if twelve and q != certify.Q34:
        raise ValueError("use the strict 17/50 test on the twelve words")
    data = certify.sample(t, x, q)
    y = data['Y']
    pop = Population(t, y, 501*y//500)
    C = data['C']
    selected = set()
    floors, tree = Counter(), Counter()
    m = support = debit = weighted = F(0)
    lower_square = F(0)
    rows = []
    for rec in data['labels']:
        z, b = rec['label']
        size = rec['size']
        vs = set(rec['list']) & pop.good
        take = set(rec['passing'])
        if twelve:
            for v, share in rec['shares']:
                gap = certify.runs(v, t-1)
                if (gap[0]//2 + gap[1]//2 == 1 and share > q and
                        all(e < 2*3**i for i, e in enumerate(gap[2:], 1))):
                    take.add(v)
        check(take <= vs and not selected.intersection(take), "label", z, b)
        selected |= take
        W = sum((pop.f[v] for v in vs & pop.marks), F(0))
        H = sum((pop.f[v] for v in take & pop.marks), F(0))
        floor = max(F(0), W-(len(vs)-len(take)))
        check(0 <= floor <= H <= len(take), z, b)
        target = (certify.step(z), b-1+z % 2)
        if target[0] > 2:
            floors[target] += floor
            tighter = max(F(0), W-subtree_cap(pop, vs-take))
            check(floor <= tighter <= H)
            tree[target] += tighter
        else:
            check(W == 0)
        m += size*len(take)
        support += size**2*bool(take)
        debit += size*min(len(take), len(vs)-W)
        weighted += size*H
        lower_square += floor**2
        rows.append((rec['label'], size, len(vs), sorted(take), W, H, floor))
    active = selected & pop.marks
    diagonal = sum((pop.f[v]**2 for v in active), F(0))
    meeting = sum((w for a, b, _, w in pop.increasing() if a in active and b in active), F(0))
    paired = diagonal+2*meeting
    full = narrow = F(0)
    for a in sorted(active):
        if pop.f[a]:
            cap, smaller = budget(pop, selected, a)
            full += cap
            narrow += smaller
    grouped = sum(v**2 for v in floors.values())
    distinct = sum(off_diagonal(v) for v in floors.values())
    tree_grouped = sum(v**2 for v in tree.values())
    tree_distinct = sum(off_diagonal(v) for v in tree.values())
    check(grouped <= tree_grouped <= paired and distinct <= tree_distinct <= 2*meeting)
    check(grouped >= lower_square and grouped <= paired, "grouped")
    check(distinct <= 2*meeting and meeting <= narrow <= full, "meetings")
    check(0 <= m-debit <= weighted <= m <= support <= C, "weights")
    check((m-debit)**2 <= support*lower_square, "support")
    check(weighted**2 <= support*paired <= support*(diagonal+2*narrow), "joint")
    return dict(t=t, X=x, q=q, twelve=twelve, C=C, N=data["N"], Y=y,
                Z=pop.Z, m=m, support=support, debit=debit, weighted=weighted,
                lower_square=lower_square, grouped=grouped, diagonal=diagonal,
                distinct_lower=distinct, distinct=2*meeting, paired=paired,
                original_upper=diagonal+2*full, restricted_upper=diagonal+2*narrow,
                tree_grouped=tree_grouped, tree_distinct=tree_distinct, rows=rows)


def inner(t, v, ratio=F(103, 150)):
    """Missing label squares at a fixed time. Does not assume maximality."""
    if not (t >= 1 and v >= 1 and 0 < ratio < 1):
        raise ValueError("require positive t, V and 0 < ratio < 1")
    sizes = Counter()
    last = {}
    images = Counter()
    image_max = {}
    for a in range(1, v+1):
        z, b = certify.label(a, t-1)
        source = z, b+1
        images[source] += 1
        image_max[source] = a
        dest = certify.step(z), b+z % 2
        if dest[0] > 2:
            sizes[dest] += 1
            last[dest] = a

    arrivals = correction = total = 0
    edges = {}
    incoming = Counter()
    for key in sizes:
        z, b = key
        if not images[key]:
            continue
        size = images[key]
        total += size**2
        target = certify.step(z), b-1+z % 2
        if target[0] <= 2:
            arrivals += size**2
        elif last[key] > ratio*image_max[key]:
            correction += size**2
            # The smallest correction product on this list is at its maximum.
            product_at_max = F(2**(t-1)*z, 3**(b-1)*image_max[key])
            check(2*product_at_max > 3*ratio)
        else:
            check(target in sizes and last[key] < last[target])
            edges[key] = target
            incoming[target] += size
    check(all(incoming[key] <= sizes[key] for key in sizes))
    heads = [key for key in sizes if not incoming[key]]
    head_square = sum(sizes[key]**2 for key in heads)
    depths, counts = {}, Counter()
    for key in sorted(sizes, key=last.get, reverse=True):
        j = depths[key] = depths[edges[key]]+1 if key in edges else 0
        counts[j] += 1
        check(counts[j] <= len(heads) and last[key] <= v*ratio**j)
    C = certify.square(sizes)
    check(total-arrivals-correction <= C-head_square)
    return dict(V=v, N=sum(sizes.values()), C=C, full=total, arrivals=arrivals,
                correction=correction, heads=len(heads), head_square=head_square,
                edges=len(edges), targets=len(incoming), levels=dict(counts))


def run_checks():
    graph = inner(28, 501)
    check([graph[k] for k in ("edges", "targets", "C", "full", "arrivals",
                              "correction", "head_square")] == [60, 59, 760, 748, 49, 49, 104])
    print("Missing image labels", graph)
    for t, x, val in [(17, 67, F(6692, 1089)), (72, 199, F(256, 121))]:
        result = joint(t, x)
        check(result["tree_grouped"] == result["restricted_upper"] == result["paired"] == val)
        check(result["tree_distinct"] == result["distinct"])
        if t == 17:
            check([result[k] for k in ("C", "m", "support", "diagonal", "distinct",
                                       "grouped", "original_upper")] ==
                  [27, 17, 27, F(5636, 1089), F(32, 33), val, F(7748, 1089)])
            pair, h, weights = (86, 89), 11, [F(16, 33), 1]
        else:
            check([result[k] for k in ("C", "m", "support", "diagonal", "distinct",
                                       "grouped", "distinct_lower")] ==
                  [28, 11, 19, F(146, 121), F(10, 11), F(25, 121), 0])
            pair, h, weights = (290, 299), 15, [F(5, 11), 1]
        pop = Population(t, result["Y"], result["Z"])
        check([pop.f[v] for v in pair] == weights and pop.meeting(*pair) == h)
        if t == 72:
            check(pop.groups[5][pop.paths[293][5]] == [292, 293, 294] and pop.f[293] == 0)
            check(pop.groups[71][(5, 41)] == [290, 291, 292, 293, 294, 299])
        print("Joint test", t, x, result["grouped"], result["tree_grouped"],
              result["restricted_upper"])
        print("Inner lists", inner(t, x))
    p, d, j = F(1, 4), F(".022"), F(".0064")
    m = F(".062")
    check((m-d)**2 == p*j)
    check(2*m-F(2, 9)*m**2/p == F(16957, 140625) < F(".120884"))
    check(2*m-F(2, 9)*m**2 > F(".120884"))
    alpha = F(".274")
    check(F(103, 150)**3 < ((1-alpha)/(1+alpha))**2)
    M = F("2.6972")
    check(1/M-F(".379116")+F(2, 9)*alpha/M**2 > 0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sample', nargs=2, type=int, metavar=('T', 'X'))
    parser.add_argument('--test', choices=('3/8', '17/50', 'twelve'), default='3/8')
    args = parser.parse_args()
    if args.sample:
        t, x = args.sample
        twelve = args.test == 'twelve'
        q = certify.Q34 if twelve else F(args.test)
        print(json.dumps(dict(joint=joint(t, x, q, twelve), inner=inner(t, x)),
                         default=str, indent=2))
    else:
        run_checks()
