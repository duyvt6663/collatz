"""Exact finite tests for inverse trits and signed comparisons (Python 3.9+)."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
import json
from math import isqrt

if __package__:
    from .mergers import inverse_starts, trajectory
else:
    from mergers import inverse_starts, trajectory


Q = F("0.3522")
TARGET = F("0.15749")


def fixed_minimum(n, r, q):
    """Shortest path over the possible numbers deleted in each nested set."""
    r = min(r, n[0]-1)
    costs = [0]*(r+1)
    parents = []
    for u, v in zip(n, n[1:]):
        # b deletions in the inner set, d-b in the difference.
        layer = [min((costs[d] + ((v-b)*q.denominator > (u-d)*q.numerator), d)
                     for d in range(b, min(r, b+u-v)+1))
                 for b in range(min(r, v-1)+1)]
        costs = [pair[0] for pair in layer]
        parents.append([pair[1] for pair in layer])
    best, b = min((c, b) for b, c in enumerate(costs))
    deleted = [b]
    for layer in reversed(parents):
        deleted.append(layer[deleted[-1]])
    return best, deleted[::-1]


def price_range(n, prices, caps=None):
    """Range over nested profiles with fixed first and last counts."""
    partial = [F(0)]
    for p in prices:
        partial.append(partial[-1]+p)
    # A failed inverse odd step costs half the price at that step.
    failures = [s-p/2 for s, p in zip(partial, prices)]
    base = n[-1]*partial[-1]
    need = n[0]-n[-1]
    if caps is None:
        return [base+need*c for c in (min(failures), max(failures))]
    if len(caps) != len(prices) or min(caps) < 0 or sum(caps) < need:
        raise ValueError("insufficient failure capacities")
    result = []
    for reverse in (False, True):
        remaining = need
        value = base
        for rate, capacity in sorted(zip(failures, caps), reverse=reverse):
            taken = min(remaining, capacity)
            value += rate*taken
            remaining -= taken
        result.append(value)
    return result


def interval_caps(lo, hi, y, a):
    counts = [(hi-y)//3**j - (lo-1-y)//3**j for j in range(a+1)]
    return [u-v for u, v in zip(counts, counts[1:])]


def profile(n, r=1, q=Q, prices=None):
    if len(n) < 2 or n[-1] < 1 or any(v > u for u, v in zip(n, n[1:])):
        raise ValueError("need nonincreasing positive counts n0,...,na with a >= 1")
    if r < 0 or not F(1, 3) < q < F(1, 2):
        raise ValueError("need a nonnegative deletion budget and 1/3 < q < 1/2")
    if prices is None:
        prices = [F(3**j) for j in range(len(n)-1)]
    prices = list(map(F, prices))
    if len(prices) != len(n)-1 or min(prices) < 0:
        raise ValueError("supply one nonnegative price per inverse odd step")
    best, removed = fixed_minimum(n, r, q)
    local = strong = small = 0
    margins = []
    for u, v in zip(n, n[1:]):
        d = min(r, v-1)
        local += v-d > q*(u-d)
        small += v <= r and u <= r+2
        strong += v-q*u > (1-q)*r
        margins.append(F(3*v-u, 2))
    return dict(counts=n, threshold=q, budget=r, high_sites=sum(
        v > q*u for u, v in zip(n, n[1:])), fixed_min=best,
        removed_counts=removed, switching_min=local, small_sites=small,
        forced_surpluses=max(0, best-small), actual_surpluses=strong,
        signed_sites=margins, signed_sum=sum(margins),
        geometric_sum=F(3**(len(n)-1)*n[-1]-n[0], 2),
        prices=prices, priced_sum=sum(p*m for p, m in zip(prices, margins)),
        possible_range=price_range(n, prices))


def group_profile(t, z, b, x, h, **options):
    """Terminal group T^t v=z, J_t(v)=b. The inverse word comes from x."""
    if not (0 <= b <= t and z > 0 and x > 0 and h > 0):
        raise ValueError("invalid group or prefix")
    path = trajectory(x, h)
    y, a = path[-1]
    if not a or trajectory(y, t)[-1] != (z, b):
        raise ValueError("the word needs an odd step and must end in this group")
    group = sorted(inverse_starts(t, z, b))
    n = [sum((v-y) % 3**j == 0 for v in group) for j in range(a+1)]
    # Independently check the congruences using states before each odd inversion.
    states = {v: v for v in group}
    j = 0
    for value, _ in reversed(path[:-1]):
        if value % 2:
            j += 1
            states = {v: (2*w-1)//3 for v, w in states.items() if w % 3 == 2}
            assert set(states) == {v for v in group if (v-y) % 3**j == 0}
        else:
            states = {v: 2*w for v, w in states.items()}
    assert states[y] == x
    result = profile(n, **options)
    removed = result["removed_counts"]+[0]
    by_depth = defaultdict(list)
    for v in group:
        if v != y:
            depth = next((j for j in range(a) if (v-y) % 3**(j+1)), a)
            by_depth[depth].append(v)
    deleted = [v for j in range(a+1)
               for v in by_depth[j][:removed[j]-removed[j+1]]]
    caps = interval_caps(group[0], group[-1], y, a)
    result.update(group=[t, z, b], start=x, length=h, endpoint=y, witness=deleted,
                  span=[group[0], group[-1]], failure_caps=caps,
                  interval_range=price_range(n, result["prices"], caps))
    return result


def match(rows):
    """Compare two finite measures at the states where the residue is read."""
    mu, nu = Counter(), Counter()
    for v, a, b in rows:
        if v <= 0 or min(a, b) < 0:
            raise ValueError("need a positive state and nonnegative masses")
        mu[v] += F(a)
        nu[v] += F(b)
    def signed(m):
        return sum((w if v % 3 == 2 else -w/2 for v, w in m.items()), F(0))
    def terms(scale):
        missing = sum(max(0, mu[v]-scale*nu[v]) for v in mu)
        extra = sum(max(0, scale*nu[v]-mu[v]) for v in nu)
        return dict(missing=missing, excess=extra, upper=scale*proxy+missing+F(extra, 2))
    proxy = signed(nu)
    # First breakpoint at which the right slope becomes nonnegative.
    demand = sum(w for v, w in nu.items() if v % 3 != 2)
    scale = F(0)
    if demand > 0:
        for ratio, weight in sorted((mu[v]/w, w) for v, w in nu.items() if w):
            demand -= weight
            if demand <= 0:
                scale = ratio
                break
    return dict(target_signed=signed(mu), proxy_signed=proxy, unit=terms(F(1)),
                best_scale=scale, best=terms(scale))


def cover(target, supports, bounds, witness=()):
    """Check a common lower certificate and an optional fractional obstruction."""
    mu, nu, spec = Counter(), defaultdict(Counter), {}
    for v, w in target:
        if int(v) <= 0 or F(w) < 0:
            raise ValueError("invalid target state or weight")
        mu[int(v)] += F(w)
    for name, v, w in supports:
        if int(v) <= 0 or F(w) < 0:
            raise ValueError("invalid support state or weight")
        nu[name][int(v)] += F(w)
    for name, demand, price in bounds:
        if name in spec or min(F(demand), F(price)) < 0:
            raise ValueError("use each bound once with a nonnegative demand and price")
        spec[name] = F(demand), F(price)
    if not mu or not nu or spec.keys() != nu.keys():
        raise ValueError("need target states and matching names in --support and --bound")
    states = set(mu).union(*nu.values())
    actual = {v: F(v % 3 != 2) for v in states}
    x = {}
    for v, w in witness:
        v = int(v)
        if v not in states or v in x or not 0 <= F(w) <= 1:
            raise ValueError("use each witness state once with a value in [0,1]")
        x[v] = F(w)
    if x and x.keys() != states:
        raise ValueError("a fractional witness must specify every state")
    candidate = x or actual
    load = Counter()
    reward = F(0)
    for name, (demand, price) in spec.items():
        row = nu[name]
        if sum(w*actual[v] for v, w in row.items()) < demand:
            raise ValueError(f"{name} demand exceeds the actual mass outside residue two")
        if sum(w*candidate[v] for v, w in row.items()) < demand:
            raise ValueError(f"witness violates {name}")
        reward += price*demand
        for v, w in row.items():
            load[v] += price*w
    excess = sum(max(0, load[v]-mu[v]) for v in states)
    lower = max(F(0), reward-excess)
    upper = sum(w*candidate[v] for v, w in mu.items())
    assert lower <= upper
    required = F(2, 3)*(sum(mu.values())-TARGET)
    return dict(reward=reward, excess=excess, outside_lower=lower, outside_upper=upper,
                witness="fractional" if x else "actual", optimal=lower == upper,
                signed_upper=sum(mu.values())-F(3, 2)*lower, required_outside=required,
                comparison=("meets_numeric_target" if lower >= required else
                            "insufficient_constraints" if upper < required else "unresolved"))


def example_cover(theta):
    return cover([(2, "1/10"), (3, "9/20"), (6, "9/20")],
                 [("all", v, 1) for v in (2, 3, 6)]+[("part", v, 1) for v in (3, 6)],
                 [("all", 2, "1/10"), ("part", theta, "7/20")],
                 [(2, 2-theta), (3, theta/2), (6, theta/2)])


def tree_bound(horizon=500, cutoff=2**20):
    """Bound the signed average from below. Round each leaf upwards."""
    frontier = {0: 1}
    total = leaves = F(0)
    scale = 10**17
    for h in range(horizon+1):
        new = defaultdict(int)
        for p, count in frontier.items():
            c, d = 3**p, 2**h
            if h == horizon or c < d:
                root = isqrt(c*scale**2//d)+1
                leaves += F(count*root, d*scale)*(1+F(h, 3*cutoff))**2
            else:
                total += F(count, c)
                new[p] += count
                new[p+1] += count
        frontier = new
    return dict(horizon=horizon, cutoff_floor=cutoff, weight=total,
                leaf_upper=leaves, lower=3*(1-leaves)/(2*total))


def descent_check(limit=2**20):
    """Strong induction on the start, with a finite failure condition."""
    longest = 0
    for v in range(3, limit+1):
        x = v
        for step in range(1, 1001):
            x = (3*x+1)//2 if x % 2 else x//2
            if x < v:
                longest = max(longest, step)
                break
        else:
            raise ValueError(f"no descent verified for {v}")
    return longest


def shifted_test(t, cutoff, horizon):
    """Small exhaustive check. No maximizing property is assumed for cutoff."""
    if not (1 <= horizon <= t and cutoff > 0):
        raise ValueError("need 1 <= horizon <= deadline and a positive cutoff")
    counts = Counter(trajectory(x, t)[-1] for x in range(1, cutoff+1))
    u = {label: n for label, n in counts.items() if label[0] > 2}
    square = sum(n*n for n in u.values())
    if square == 0:
        raise ValueError("no marked starts at this cutoff")
    lists = {}

    def radius(h, p):
        return F(3**p, 2**h)*(cutoff+F(h, 3))

    def shifted(h, p):
        if (h, p) not in lists:
            data = defaultdict(list)
            for x in range(1, int(radius(h, p))+1):
                z, n = trajectory(x, t-h)[-1]
                if (z, n+p) in u:
                    data[z, n+p].append(x)
            lists[h, p] = data
        return lists[h, p]

    def sign(x):
        return 1 if x % 3 == 2 else F(-1, 2)

    direct = Counter()
    internal = [()]
    leaves = []
    total = F(0)
    while internal:
        word = internal.pop()
        i, j = len(word), sum(word)
        if i == horizon or 3**j < 2**i:
            leaves.append(word)
            continue
        internal.extend([word+(0,), word+(1,)])
        total += F(1, 3**j)
        for label, row in shifted(i+1, j+1).items():
            for x in row:
                direct[word, label, x] += F(u[label], 3**j)
    # Reconstruct every occurrence from the terminal lists. Keep the
    # prefix in the key so repeated shifts are charged with their multiplicity.
    reconstructed = Counter()
    inner = edge = boundary = leaf = F(0)
    for word in leaves:
        h, a = len(word), sum(word)
        base = F(3**a*cutoff, 2**h)
        for label, row in shifted(h, a).items():
            states = {y: y for y in row}
            n0 = sum(y <= base for y in row)
            leaf += F(u[label]*len(row), 3**a)
            # y = slope*x+intercept is the forward suffix.
            slope, intercept = F(1), F(0)
            for i in reversed(range(h)):
                bit, j = word[i], sum(word[:i])
                child = radius(i+1, j+bit)
                parent = radius(i, j)
                for y, x in states.items():
                    assert y == slope*x+intercept
                    assert (x <= child) == (y <= slope*child+intercept)
                    if bit and x <= child:
                        price = F(u[label], 3**j)
                        reconstructed[word[:i], label, x] += price
                        if y > base:
                            edge += price*sign(x)
                states = ({y: (2*x-1)//3 for y, x in states.items() if x % 3 == 2}
                          if bit else {y: 2*x for y, x in states.items()})
                # The first boundary crossed during inversion, if any.
                for y, x in states.items():
                    if x > parent and ((3*x+1)//2 if bit else x//2) <= child:
                        boundary += F(u[label], 3**j)
                if bit:
                    intercept += slope/2
                slope *= F(3 if bit else 1, 2)
            na = sum(y <= base for y in states)
            inner += F(3*u[label], 2)*(na-F(n0, 3**a))
    assert direct == reconstructed
    signed = sum((price*sign(v) for (_, _, v), price in direct.items()), F(0))
    assert signed == inner+edge == F(3, 2)*(square-leaf+boundary)
    norm = square*total
    return dict(deadline=t, cutoff=cutoff, horizon=horizon, square=square,
                survives=all(trajectory(z, horizon)[-1][0] > 2 for z, _ in u),
                occurrences=len(direct), weight=total, average=signed/norm,
                inner=inner/norm, outer=edge/norm, leaf_ratio=leaf/square,
                boundary_ratio=boundary/square)


def examples():
    return dict(switch=group_profile(9, 11, 3, 179, 3),
                negative=group_profile(17, 11, 5, 4425, 6),
                same_total=[group_profile(7, 20, 2, x, 4) for x in (497, 483)],
                shifted=shifted_test(62, 31, 3),
                weak=example_cover(F(1)), threshold=example_cover(F(54251, 52500)),
                overlap=match([(2, 1, 2), (3, 2, 1)]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--example", action="store_true")
    mode.add_argument("--counts", nargs="+", type=int, metavar="N")
    mode.add_argument("--group", nargs=5, type=int, metavar=("T", "Z", "B", "X", "H"),
                      help="complete inverse group with prefix T^H(X) in it")
    mode.add_argument("--shift", nargs=3, type=int, metavar=("T", "X", "H"),
                      help="small deadline, cutoff, tree depth (exponential)")
    mode.add_argument("--match", nargs=3, action="append", metavar=("STATE", "TARGET", "PROXY"))
    mode.add_argument("--target", nargs=2, action="append", metavar=("STATE", "MASS"))
    parser.add_argument("--support", nargs=3, action="append", metavar=("NAME", "STATE", "MASS"))
    parser.add_argument("--bound", nargs=3, action="append", metavar=("NAME", "DEMAND", "PRICE"))
    parser.add_argument("--witness", nargs=2, action="append", metavar=("STATE", "FRACTION"))
    mode.add_argument("--certificate", action="store_true", help="replay depth 500 and descent")
    parser.add_argument("--remove", type=int, metavar="R", help="at most R singletons (default 1)")
    parser.add_argument("--q", type=F)
    parser.add_argument("--prices", type=F, nargs="+")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    opts = {k: v for k, v in (("r", args.remove), ("q", args.q), ("prices", args.prices))
            if v is not None}
    if opts and not (args.counts or args.group):
        parser.error("--remove, --q and --prices require --group or --counts")
    if (args.support or args.bound or args.witness) and not args.target:
        parser.error("--support, --bound and --witness require --target")
    try:
        if args.counts:
            result = profile(args.counts, **opts)
        elif args.group:
            result = group_profile(*args.group, **opts)
        elif args.shift:
            result = shifted_test(*args.shift)
        elif args.match:
            result = match((int(v), F(a), F(b)) for v, a, b in args.match)
        elif args.target:
            result = cover(args.target, args.support or [], args.bound or [], args.witness or [])
        elif args.certificate:
            result = tree_bound()
            result["max_first_descent"] = descent_check()
            result["exceeds_target"] = result["lower"] > TARGET
        else:
            result = examples()
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    result.update(status="needs_transfer")
    if args.json:
        print(json.dumps(result, default=str, indent=2))
    else:
        print("Finite arithmetic only. The signed upper bound at late peaks remains open.")
        for key, value in result.items():
            if isinstance(value, dict) and "fixed_min" in value:
                print(f"{key}  counts {value['counts']}  fixed {value['fixed_min']}  "
                      f"switching {value['switching_min']}  signed {value['signed_sum']}")
            elif key == "same_total":
                for row in value:
                    print(f"{key}  counts {row['counts']}  high {row['high_sites']}  "
                          f"geometric {row['geometric_sum']}")
            elif isinstance(value, F) and value.denominator.bit_length() > 100:
                print(key, f"{float(value):.12g}")
            else:
                print(key, json.dumps(value, default=str) if isinstance(value, (dict, list)) else value)


if __name__ == "__main__":
    main()
