"""Small exact examples for Synchronized pairs in the Collatz map (Python 3.9+).

The fixed-window mode never asserts that its interval maximizes a ratio.
A peak is reported only after an exhaustive search and a certified tail.
"""
import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations


def advance(v):
    return (3*v+1)//2 if v % 2 else v//2


def label(v, t):
    j = 0
    for _ in range(t):
        j += v % 2
        v = advance(v)
    return v, j


def peak(t, trial, limit=500_000):
    """Return least maximizing X, C(X), and certified search horizon."""
    if not 1 <= trial <= limit or t < 0:
        raise ValueError("require 1 <= trial <= scan limit and nonnegative deadline")
    counts = Counter(label(x, t) for x in range(1, trial+1))
    trial_c = sum(n*n for (v, _), n in counts.items() if v > 2)
    if not trial_c:
        raise ValueError("no marks at trial height, choose a larger trial")
    # For any U > stop, 1/U < trial_c/trial^3.
    stop = trial**3 // trial_c
    if stop > limit:
        raise ValueError(f"need {stop} starts for this trial, scan limit is {limit}")
    counts.clear()
    c = best = 0
    at = 1
    for x in range(1, stop+1):
        key = label(x, t)
        if key[0] > 2:
            c += 2*counts[key]+1
            counts[key] += 1
            if c*at**3 > best*x**3:
                at, best = x, c
    return at, best, stop


def signed(members, good):
    """Signed excess in units of the quota. Keep the complete denominator."""
    return F(50*sum(v in good for v in members)-17*len(members), 33)


def optimal_prefix(caps):
    """Maximize sum(c_i*z_i) subject to individual and cumulative upper bounds.

    Each input triple is (u_i, d_i, c_i) in time order. The coefficients c_i
    must be nonnegative and nondecreasing. A fixed start with final weight
    zero contributes no pairs and needs no optimization.
    """
    total = previous = F(0)
    for u, d, c in caps:
        if u < 0 or d < 0 or c < previous:
            raise ValueError("require nonnegative bounds and nondecreasing coefficients")
        total = min(total+u, d)
        previous = c
    solution = []
    value = F(0)
    for u, _, c in reversed(caps):
        take = min(u, total)
        value += c*take
        solution.append(take)
        total -= take
    return value, solution[::-1]



class Population:
    """All groups through Z, retaining starts in residue 2 through Y."""
    def __init__(self, t, Y, Z):
        if t < 0 or not 1 <= Y <= Z:
            raise ValueError("require nonnegative t and 1 <= Y <= Z")
        self.t, self.Y, self.Z = t, Y, Z
        self.good = set(range(2, Y+1, 3))
        # A row at age k is indexed by the actual start, including unmarked ones.
        self.paths = {v: [(v, 0)] for v in range(1, Z+1)}
        self.groups = []
        self.weights = []
        f = {v: F(int(v in self.good)) for v in self.paths}
        for k in range(t+1):
            groups = defaultdict(list)
            for v, path in self.paths.items():
                if k:
                    value, j = path[-1]
                    path.append((advance(value), j+value % 2))
                groups[path[-1]].append(v)
            for vs in groups.values():
                if len(vs) == 1:
                    continue
                before = sum(f[v] for v in vs)
                cap = max(F(0), signed(vs, self.good))
                if before:
                    factor = cap / before
                    for v in vs:
                        f[v] *= factor
            self.groups.append(dict(groups))
            self.weights.append(f.copy())
        self.marks = {v for v, path in self.paths.items() if path[-1][0] > 2}
        self.S = self.good & self.marks
        self.f = f

    def meeting(self, a, b):
        for i, (x, y) in enumerate(zip(self.paths[a], self.paths[b])):
            if x == y:
                return i
        return None

    def increasing(self):
        """Each positive pair once, oriented by start, independent of last parity."""
        for (z, _), vs in self.groups[-1].items():
            if z > 2:
                for a, b in combinations((v for v in vs if self.f[v]), 2):
                    yield a, b, self.meeting(a, b), self.f[a]*self.f[b]

    def ledger(self):
        """Compute the two merger sums in the paper without enumerating pairs."""
        positive = cancelled = first = F(0)
        for k in range(1, self.t+1):
            for vs in self.groups[k].values():
                if vs[0] not in self.marks:
                    continue
                children = {self.paths[x][k-1] for x in vs}
                if len(children) < 2:
                    continue
                left, right = (self.groups[k-1][key] for key in children)
                first += sum(self.f[x] for x in left)*sum(self.f[y] for y in right)
                u, v = sorted((signed(left, self.good), signed(right, self.good)))
                if u > 0:
                    positive += 2*u*v
                elif u < 0 < v:
                    cancelled += v*v - max(0, u+v)**2
        diagonal = sum((self.f[v]**2 for v in self.S), F(0))
        return dict(diagonal=diagonal, increasing=first, positive=positive,
                    cancelled=cancelled, R=diagonal+2*first)

    def residue_counts(self):
        """Section 11. All three estimates use marked groups through Y."""
        terminal = Counter()
        favorable = Counter()
        parts = defaultdict(list)
        for x in self.marks:
            if x > self.Y:
                continue
            path = self.paths[x]
            terminal[path[-1]] += 1
            favorable[path[-1]] += int(x in self.good)
            h = next((i for i,(z,j) in enumerate(path[:-1]) if j == 1 and z % 2),
                     self.t)
            parts[h, path[h]].append(x)
        early = Counter()
        for members in parts.values():
            key = self.paths[members[0]][-1]
            early[key] += max(0,625*sum(x in self.good for x in members)-216*len(members))
        final = {key: max(0,625*favorable[key]-216*n) for key,n in terminal.items()}
        unit = F(99,40900)
        return dict(rho=F(216,625),
                    H=sum(favorable[key]**2 for key in terminal if final[key]),
                    R_star=unit**2*sum(v*v for v in final.values()),
                    before_second_odd_upper=unit**2*sum(v*v for v in early.values()))

    def singles(self, age):
        return Counter(len(vs) for vs in self.groups[age].values()
                       if vs[0] in self.marks and sum(v in self.good for v in vs) == 1)

    def boundary(self):
        def ordered(k):
            return sum(g*(g-1) for g in Counter(self.paths[v][k] for v in self.S).values())
        return ordered(self.t)-ordered(self.t-1) if self.t else 0

    def successor(self, X):
        """One-step identity at the same cutoff. No re-maximization at t+1."""
        if self.Y != (3*X+1)//2:
            raise ValueError("successor identity requires Y = floor((3X+1)/2)")

        def square(counts):
            return sum(n*n for n in counts.values())

        e = Counter(self.paths[x][-1] for x in self.marks if x <= X//2)
        n = Counter(self.paths[x][-1] for x in self.marks)
        start = Counter(self.paths[x][-1] for x in self.marks if x <= X)
        g_shifted = Counter((z, j+1) for z, j in (self.paths[x][-1] for x in self.S))
        cross = sum(v*n[z, j-1] for (z, j), v in e.items())
        denom = square(e)*square(n)
        arrival = sum(v*v for (z, _), v in start.items() if z == 4)
        after = square(e + g_shifted)
        return dict(e_squared=square(e), n_squared=square(n), cross=cross,
                    theta_squared=F(cross**2, denom) if denom else F(0),
                    D4=arrival, next_C=after, B_plus=after-square(start)+arrival)

    def crossings(self, n, Q):
        """Early descent and boundary costs in ordered pairs, including equality."""
        if n < 1 or Q <= 1:
            raise ValueError("require positive horizon and threshold greater than 1")
        counts = Counter(self.paths[x][-1] for x in self.marks)
        removed = Counter()
        first = Counter()
        for x in self.marks:
            v, j = x, 0
            for i in range(1, n+1):
                j += v % 2
                v = advance(v)
                if 2**i >= Q * 3**j:
                    removed[self.paths[x][-1]] += 1
                    first[i] += 1
                    break
        lost = sum(r*(2*counts[k]-r) for k, r in removed.items())
        boundary = sum(m*m for (z, _), m in counts.items() if label(z, n)[0] <= 2)
        return dict(horizon=n, threshold=Q, first_by_age=dict(sorted(first.items())),
                    pairs_touching_removed=lost, boundary_energy=boundary)

    def outgoing(self, a):
        """Report the joint bound for all positive partners larger than a."""
        if not 1 <= a <= self.Z:
            raise ValueError("smaller start must be in the window")
        if a not in self.S or not self.f[a]:
            return dict(start=a, active=False, mergers=[], mass=F(0),
                        separate_bound=F(0), cumulative_bound=F(0))
        mergers, caps = [], []
        path = self.paths[a]
        for i in range(1, self.t+1):
            group = self.groups[i][path[i]]
            child = self.groups[i-1][path[i-1]]
            if len(child) == len(group):
                continue
            other = [v for v in group if self.paths[v][i-1] != path[i-1]]
            excess = signed(other, self.good)
            previous = self.weights[i-1]
            y, j = path[i]
            correction = F(y*2**i, 3**j)-a
            gaps = min(correction, self.Y-a)//3
            c = self.f[a]**2/previous[a]
            z = sum((previous[v] for v in other if v > a), F(0))
            # Between mergers u_i=0 and the distance bound cannot decrease.
            caps.append((max(F(0), excess), gaps, c))
            mergers.append(dict(time=i, size=len(other), favorable=sum(v in self.good for v in other),
                                signed_excess=excess, relative_excess=excess/signed(child, self.good),
                                weight=self.weights[i][a], gap_bound=gaps,
                                coefficient=c, partner_weight=z, mass=c*z))
        optimum, solution = optimal_prefix(caps)
        for event, z_star in zip(mergers, solution):
            event["maximizing_weight"] = z_star
        return dict(start=a, active=True, mergers=mergers,
                    mass=sum((event["mass"] for event in mergers), F(0)),
                    separate_bound=sum((c*min(u,d) for u,d,c in caps), F(0)),
                    cumulative_bound=optimum)


    def incoming(self, b):
        """Report the rank inequality at s=1 on a fixed larger start."""
        if not 1 <= b <= self.Z:
            raise ValueError("anchor must be in the window")
        rows = defaultdict(list)
        if b in self.S:
            for a in self.groups[-1][self.paths[b][-1]]:
                if a < b and a in self.S:
                    rows[self.meeting(a, b)].append(a)
        dates, candidates = [], []
        for h, starts in sorted(rows.items()):
            earlier = self.weights[h-1]
            cap = earlier[b]*sum(earlier[a] for a in starts)
            surviving = [a for a in starts if self.f[b]*self.f[a]]
            mass = self.f[b]*sum(self.f[a] for a in surviving)
            candidates.append(dict(h=h, starts=starts, pre_contact_upper=cap, mass=mass))
            if surviving:
                dates.append(dict(h=h, starts=surviving, mass=mass,
                                  max_gap=max((b-a)//3 for a in surviving)))
        mass = sum((r["mass"] for r in dates), F(0))
        largest = max((r["mass"] for r in dates), default=F(0))
        bound = 2*largest*sum(r["max_gap"] for r in dates)
        caps = []
        for k, f in enumerate(self.weights):
            # Prefix sums over *all* earlier favorable inputs, including nonpartners.
            prefix = [F(0)]
            for j in range(1, max((r["max_gap"] for r in dates), default=0)+1):
                prefix.append(prefix[-1]+f[b]*f[b-3*j])
            cap = sum((r["mass"]*(2*prefix[r["max_gap"]]-r["mass"]) for r in dates), F(0))
            caps.append(cap)
        return dict(anchor=b, candidate_dates=candidates, dates=dates,
                    mass=mass, mass_squared=mass**2,
                    rank_upper_on_square=bound, interval_uppers_by_age=caps)


def report(deadline, *, trial=None, through=None, anchor=None, smaller=None,
           limit=500_000, screen=None):
    if (trial is None) == (through is None):
        raise ValueError("choose one of trial or through")
    result = dict(deadline=deadline)
    if trial is None:
        result.update(mode="fixed window", Y=through, Z=through)
    else:
        X, C, end = peak(deadline, trial, limit)
        Y = (3*X+1)//2
        result.update(mode="certified peak", X=X, C=C, scan_through=end,
                      Y=Y, Z=501*Y//500)
    pop = Population(deadline, result["Y"], result["Z"])
    if trial is not None:
        starts = [v for v in pop.marks if v <= X]
        result.update(N=len(starts), M=F(C, len(starts)),
                      A=sum(pop.paths[v][-1][0] == 4 for v in starts),
                      successor=pop.successor(X))
    if screen is not None:
        result["screen"] = pop.crossings(*screen)
    singletons = pop.singles(deadline)
    result.update(favorable_marks=len(pop.S), U1=singletons[1], U2=singletons[2],
                  boundary=pop.boundary(), ledger=pop.ledger(), residues=pop.residue_counts())
    if smaller is not None:
        result["outgoing"] = pop.outgoing(smaller)
    if anchor is not None:
        result["incoming"] = pop.incoming(anchor)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deadline", type=int, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--trial", type=int, help="trial height for the cubic maximum")
    mode.add_argument("--through", type=int, help="fixed Y=Z, no peak claim")
    parser.add_argument("--smaller", type=int, help="smaller start for cumulative partner bounds")
    parser.add_argument("--anchor", type=int, help="larger start for a first-contact table")
    parser.add_argument("--limit", type=int, default=500_000, help="peak scan limit")
    parser.add_argument("--screen", nargs=2, type=int, metavar=("N", "Q"),
                        help="measure ordered losses at first crossing of Q by age N")
    try:
        print(json.dumps(report(**vars(parser.parse_args())), indent=2, default=str))
    except ValueError as error:
        parser.error(str(error))
