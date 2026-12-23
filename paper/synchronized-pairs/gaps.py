"""Gap classes at their actual height cutoff. Exact arithmetic, Python 3.9+."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import islice, product
import json
from math import ceil

if __package__:
    from .mergers import trajectory
else:
    from mergers import trajectory

C0 = F(19, 54)
FLOOR = 2**20
ROWS = [(F(3, 2), 1, 2, F(".34")),
        (F(3, 2), 2, 3, F(".35")),
        (F(3, 2), 2, 5, C0),
        (F(23, 16), 2, 4, C0),
        (F(23, 16), 2, 5, F(".3521")),
        (F(23, 16), 2, 7, F(".35217"))]


def gaps(x, t):
    """Initial, intermediate and trailing even runs, including zero runs."""
    out = [0]
    for _ in range(t):
        if x % 2:
            out.append(0)
            x = (3*x+1)//2
        else:
            out[-1] += 1
            x //= 2
    return out


def sizes(r, A):
    """h_i(a) for i <= r and a <= A. The initial gap absorbs the remainder."""
    table = [[1]*(A+1)]
    w = 1
    for _ in range(r):
        row = table[-1].copy()
        for a in range(w, A+1):
            row[a] += row[a-w]
        table.append(row)
        w *= 3
    return table


def phase_counts(n, signs, A, shift, blocks):
    """Count a run of whole blocks. Their Fourier coefficient is 0 or ±omega^j."""
    u = 1
    for i, s in enumerate(signs):
        digit = A % 3 if i+1 < len(signs) else (blocks-1) % 3
        if digit == 2:
            u = 0
            break
        if digit == 1:
            u = -u
            shift -= s
        A //= 3
    result = [(n-u)//3]*3
    result[shift % 3] += u
    assert sum(result) == n and min(result) >= 0
    return result


class GapClass:
    """One class given a member, the label age, and how many odd positions vary."""
    def __init__(self, x, t, r):
        if x < 1 or t < 1 or r < 1:
            raise ValueError("need positive member, time and rank")
        e = gaps(x, t)
        if r >= len(e):
            raise ValueError("rank exceeds the actual number of odd steps")
        d = [e[0] % 2]+[e[i] % (2*3**(i-1)) for i in range(1, r+1)]
        A = (sum(e[:r+1])-sum(d))//2
        star = x
        actual, first = e[0], d[0]+2*A
        self.times = []
        for i in range(1, r+1):
            self.times.append(first)
            delta, rem = divmod(2**first-2**actual, 3**i)
            assert rem == 0
            star -= delta
            first += d[i]+1
            actual += e[i]+1
        assert star > 0
        self.star, self.r, self.A = star, r, A
        self.signs = [(-1)**v for v in self.times]
        self.table = sizes(r, A)

    def through(self, limit):
        """Residue counts of all class members <= limit, without listing them."""
        counts = [0]*3
        if limit < self.star:
            return counts
        start, budget = self.star, self.A
        for i in range(self.r, 0, -1):
            w = 3**(i-1)
            if w > budget:
                continue
            # First member of each block with the higher coordinates fixed.
            def first(b):
                shift = 2*(self.A-budget)
                return start+sum((2**(j-shift)-2**(j-shift-2*b*w))//3**k
                                 for k, j in enumerate(self.times[:i], 1))
            lo, hi = 0, budget//w+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                if first(mid) <= limit:
                    lo = mid
                else:
                    hi = mid
            if lo:
                n = self.table[i][budget]-self.table[i][budget-lo*w]
                whole = phase_counts(n, self.signs[:i], budget, start, lo)
                counts = [a+b for a, b in zip(counts, whole)]
                start = first(lo)
                budget -= lo*w
        counts[start % 3] += 1
        return counts

    def report(self, limit, low=1):
        if not 1 <= low <= limit:
            raise ValueError("need 1 <= lower endpoint <= cutoff")
        inside = self.through(limit)
        before = self.through(low-1)
        selected = [a-b for a, b in zip(inside, before)]
        return dict(star=self.star, rank=self.r, A=self.A, full_size=self.table[-1][-1],
                    through=inside, interval=selected, size=sum(selected),
                    favorable_fraction=F(selected[2], sum(selected)) if sum(selected) else None,
                    prefix_cap_applies=not sum(before) and sum(inside) >= 52)


def phase_sequence(A, signs):
    """Direct enumeration for the small certificate, independent of the block sums."""
    if not signs:
        yield 0
        return
    w = 3**(len(signs)-1)
    for b in range(A//w+1):
        for v in phase_sequence(A-b*w, signs[:-1]):
            yield (v+signs[-1]*b) % 3


def prefix_certificate():
    out = []
    for r in range(1, 4):
        excess = large = -10**6
        last = count = 0
        for signs in product((-1, 1), repeat=r):
            for A in range(107):
                f = [0]*3
                for n, v in enumerate(islice(phase_sequence(A, signs), 107), 1):
                    f[v] += 1
                    count += 1
                    value = 54*max(f)-19*n
                    excess = max(excess, value)
                    if n >= 52:
                        large = max(large, value)
                    if value > 0:
                        last = max(last, n)
        out.append(dict(rank=r, checked=count, maximum=excess,
                        maximum_from_52=large, last_positive=last))
    return out


def upper_power(x, s):
    """Rational upper bound, comparing integer powers. No floating point roots."""
    if not (0 <= x <= 2 and 1 < s <= 3 and s.denominator <= 256):
        raise ValueError("need 1 < s <= 3 with denominator <= 256")
    scale = 10**24
    a, b = s.numerator, s.denominator
    num, den = x.numerator**a * scale**b, x.denominator**a
    lo, hi = 0, 8*scale
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**b*den >= num:
            hi = mid
        else:
            lo = mid
    return F(hi, scale)


def bound(s, r, k, c):
    """Lower bounds under the maximizing and survival hypotheses of Section 20."""
    if not (1 <= r and 1 <= k and F(1, 3) <= c <= F(2, 5)):
        raise ValueError("require positive r,K and 1/3 <= c <= 2/5")
    if r > 2 and c < C0:
        raise ValueError("r > 2 requires c >= 19/54")
    price = 1-c if r == 1 else 3-6*c if r == 2 else F(8, 9)
    u = upper_power(F(1, 2), s)
    v = upper_power(F(3, 2)+F(1, 2*FLOOR), s)
    # Avoid extremely long integers for large r. Replacing a large exponent
    # by 256 increases the upper bound on the tail since u < 1.
    delta = 1-u-v*(c+price*u**min(2*k, 256))
    h = u**min(2*3**r, 256)
    late = v*h/(1-h**2)
    mass = delta/(1-c)-late
    words = 2**(r+1)*3**(r*(r-1)//2)*sum(sizes(r, k-1)[r])
    return dict(s=s, rank=r, K=k, threshold=c, price=price,
                letters=3**r+2*k-1, words=words,
                signed_lower=down(delta), later_gap_cost_upper=-down(-late),
                common_mass_lower=down(mass), paired_lower=down(max(0, mass)**2),
                positive=mass > 0)


def down(x):
    return F((x*10**18)//1, 10**18)


def coverage(mass, support):
    """Sharp two-moment test for the rounded cubic threshold in Section 20.4."""
    if not 0 <= mass <= 1 or not 0 <= support <= 1:
        raise ValueError("need mass and support caps in [0,1]")
    d = F(33, 50)
    eta = F(".0007772374")
    assert bound(*ROWS[0])["common_mass_lower"] > eta

    def gain(x):
        return d*x*(2-d*x)

    required = gain(eta)
    share = min(1, mass/support) if support else F(0)
    possible = support*gain(share)
    if mass <= eta:
        lower = None
    elif mass < required/d:
        lower = (d*mass)**2/(2*d*mass-required)
    else:
        lower = required/gain(1)
    return dict(mass_cap=mass, support_cap=support, strict_mass_floor=eta,
                strict_support_floor=lower, required_gain_strict=required,
                maximum_gain=possible, share_at_maximum=share,
                excludes_if_uniform=possible <= required)


def edge(Y, k, h, c, reserve, deep, largest):
    """Upper on the omitted signed contribution, in counts of pairs, for r=1."""
    if not (2*k <= h and k >= 1 and F(1, 3) <= c <= F(2, 5)
            and Y > 0 and 0 <= deep <= reserve and largest >= 0):
        raise ValueError("invalid cutoff, depth, threshold or pair counts")
    positions = [j for j in range(2*k, min(h, Y.bit_length()))
                 if (Y >> (j-2)) % 8 == 4]
    possible = min(reserve, deep+len(positions)*largest)
    return dict(positions=positions, original=(1-c)*reserve,
                improved=(2-4*c)*reserve+(3*c-1)*possible)


def sample(t, X, r=1, k=2, c=F(".34")):
    """Direct finite replay. It neither optimizes X nor assumes a survival window."""
    if r < 1 or k < 1 or t < 3**r+2*k or X < 1:
        raise ValueError("need a positive cutoff and t >= 3^r + 2K")
    price = bound(F(3, 2), r, k, c)["price"]
    Y = (3*X+1)//2
    u, rows = Counter(), defaultdict(list)
    even, odd = Counter(), Counter()
    for y in range(1, Y+1):
        z, b = trajectory(y, t-1)[-1]
        if z <= 2:
            continue
        if 2*y <= X:
            even[z, b] += 1
            u[z, b] += 1
        rows[z, b+1].append(y)
        if y % 3 == 2:
            odd[z, b+1] += 1
            u[z, b+1] += 1
    if not u:
        raise ValueError("no marked starts")
    square = sum(n*n for n in u.values())
    # Counts before testing any words. Removing a long run gives an injection
    # into a shorter list with the same endpoint and odd count.
    shorter = Counter()
    length = 2*3**r
    while length < t and (Y >> length):
        for y in range(1, (Y >> length)+1):
            shorter[trajectory(y, t-1-length)[-1]] += 1
        length *= 3
    forced_pairs = forced_square = forced_support = actual_support = 0
    residual = budget = F(0)
    full = kept = F(0)
    first = good = both = tails = deep = 0
    records = []
    for tag, n in sorted(u.items()):
        assert n == even[tag]+odd[tag]
        row = rows[tag]
        z, b = tag
        reserve = sum(y % 4**k == 0 for y in row)
        later = shorter[z, b-1]
        cost = even[tag]+c*len(row)+price*reserve+(1-c)*later
        forced = max(0, ceil((n-cost)/(1-c)))
        forced_pairs += n*forced
        forced_square += forced**2
        forced_support += n*n*bool(forced)
        budget += min(n, cost)**2
        score = odd[tag]-c*len(row)
        # Parity words of length j are precisely the classes modulo 2^j.
        sizes_at = Counter()
        two_at = Counter()
        depth = Y.bit_length()
        for y in row:
            for j in range(depth+1):
                key = j, y % (1 << j)
                sizes_at[key] += 1
                two_at[key] += int(y % 3 == 2)
        short = F(0)
        passed = []
        cleaned = []
        for y in row:
            e = gaps(y, t-1)
            if len(e) <= r:
                continue
            A = e[0]//2 + sum(3**(i-1)*(e[i]//(2*3**(i-1))) for i in range(1, r+1))
            if A >= k:
                continue
            assert len(e) >= r+2
            short += int(y % 3 == 2)-c
            if y % 3 != 2:
                continue
            start = r+1+sum(e[:r+1])
            if all(two_at[j, y % (1 << j)] > c*sizes_at[j, y % (1 << j)]
                   for j in range(start, depth+1)):
                passed.append(y)
                if all(e[i] < 2*3**(i-1) for i in range(r+1, len(e))):
                    cleaned.append(y)
        assert forced <= len(cleaned) <= n
        actual_support += n*n*bool(cleaned)
        residual += (n-(1-c)*len(cleaned))**2
        assert score <= short+price*reserve
        assert short <= (1-c)*len(passed)
        full += n*score
        kept += n*short
        tails += n*reserve
        deep += n*sum(y % (1 << (t-1)) == 0 for y in row)
        first += n*len(passed)
        good += n*len(cleaned)
        both += len(cleaned)**2
        records.append(dict(label=tag, starts=n, original_row=len(row), multiples=reserve,
                            even=even[tag], shorter=later, cost=cost, forced=forced,
                            full=score, kept=short, passed=passed, retained=cleaned))
    assert residual <= budget <= square
    assert good**2 <= square*both
    extra = None
    if r == 1:
        extra = edge(Y, k, t-1, c, tails, deep, max(u.values()))
        assert full <= kept+extra["improved"]
    return dict(t=t, X=X, Y=Y, rank=r, K=k, threshold=c, square=square,
                full=full, kept=kept, reserve=tails, edge=extra, prefix_pairs=first,
                common_pairs=good, odd_pairs=both,
                forced_pairs=forced_pairs, forced_odd_pairs=forced_square,
                forced_support=forced_support, actual_support=actual_support,
                residual_square=residual, budget_square=budget,
                survives=all(trajectory(z, t)[-1][0] > 2 for z, _ in u),
                peak_verified=False, labels=records)


def boundary_example():
    group = GapClass(107374182400, 35, 2)
    return [group.report(y) for y in (110714712320, 110714712404)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--example", action="store_true")
    mode.add_argument("--certificate", action="store_true")
    mode.add_argument("--coverage", nargs=2, metavar=("MASS_CAP", "SUPPORT_CAP"),
                      help="conditional test at the cubic maximum for the twelve words")
    mode.add_argument("--member", nargs=4, type=int, metavar=("START", "TIME", "R", "UPPER"))
    mode.add_argument("--bound", nargs=4, metavar=("S", "R", "K", "C"))
    mode.add_argument("--sample", nargs=5, metavar=("TIME", "X", "R", "K", "C"))
    parser.add_argument("--low", type=int)
    parser.add_argument("--json", action="store_true")
    a = parser.parse_args()
    if a.low is not None and not a.member:
        parser.error("--low requires --member")
    try:
        if a.member:
            x, t, r, limit = a.member
            result = GapClass(x, t, r).report(limit, 1 if a.low is None else a.low)
        elif a.bound:
            s, r, k, c = a.bound
            result = bound(F(s), int(r), int(k), F(c))
        elif a.sample:
            t, X, r, k, c = a.sample
            result = sample(int(t), int(X), int(r), int(k), F(c))
        elif a.coverage:
            result = coverage(*map(F, a.coverage))
        elif a.certificate:
            result = dict(finite=prefix_certificate(), estimates=[bound(*p) for p in ROWS])
        else:
            result = dict(boundary=boundary_example(), estimate=bound(*ROWS[0]),
                          finite_case=sample(9, 200))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    result["status"] = "needs_transfer"
    if a.json:
        print(json.dumps(result, default=str, indent=2))
        return
    print("Conditional estimates and finite examples. The opposing upper bound remains open.")
    def display(item):
        if "signed_lower" in item:
            print(f"s={item['s']} r={item['rank']} K={item['K']} c={item['threshold']}  "
                  f"{item['words']} words through {item['letters']} letters  "
                  f"signed {float(item['signed_lower']):.9g}  "
                  f"common {float(item['common_mass_lower']):.9g}  positive={item['positive']}")
        elif "square" in item:
            print(f"t={item['t']} X={item['X']} (fixed)  C={item['square']}  "
                  f"signed {item['kept']}  forced {item['forced_pairs']}  "
                  f"retained {item['common_pairs']}  "
                  f"odd pairs {item['odd_pairs']}  survival={item['survives']}")
        elif "maximum_gain" in item:
            lower = item["strict_support_floor"]
            print("The mass cap alone is too small." if lower is None else
                  f"Required support strictly above {lower} (about {float(lower):.9g}).")
            print("Excludes a permanent miss if both caps hold together at arbitrarily "
                  "late cubic maxima." if item["excludes_if_uniform"] else
                  "The two caps pass the rounded moment test. Arithmetic feasibility is open.")
        else:
            print(json.dumps(item, default=str))
    if a.example or a.certificate:
        for key, items in result.items():
            if key != "status":
                for item in items if isinstance(items, list) else [items]:
                    display(item)
    else:
        display(result)
    print("needs_transfer")


if __name__ == "__main__":
    main()
