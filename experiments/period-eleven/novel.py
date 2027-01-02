"""Finite checks for the new-contact estimate. Python 3.10+, standard library."""
from fractions import Fraction as Q
from collections import defaultdict


def constants():
    # Height bound, tilted drift, and grid error.
    assert Q(52, 29) < 3 * Q(2, 3)  # log(2) > 2/3
    assert 3**768 > 2**(1024+190)
    assert 3**5 < 2**8 and 8*96*256 < (199*256-66-100)*5
    # Limit charge and concavity.
    a, b, c = Q(5, 8), Q(51, 16)+Q(1, 6)-Q(2, 105), Q(1, 70)-Q(7, 4)
    small, big, bound = Q(5, 4), Q(3, 2), Q('2.654')
    assert Q(125, 48) < bound and c < 0 and 2*b+6*c*small < 0
    x = Q(1369, 1000)
    assert all(a*x+b*x*x+c*x**3+(a+2*b*x+3*c*x*x)*(y-x) < bound
               for y in (small, big))

    def log_low(r):
        t = (r-1)/(r+1)
        assert 0 < t < 1
        return 2*sum(t**i / i for i in (1, 3, 5))

    q = Q(9, 64)
    loss = Q(1, 10)+Q(7, 4)*(Q(1, 4)-small*log_low(Q(6, 5)))
    lower = (1-(q/40+(1-q)*loss)/(q*log_low(Q(9, 8))
                                  +(1-q)*log_low(big)))/bound
    assert lower > Q('0.25007')
    assert lower*6/2 > Q('.75') and lower*Q('3.12')/2 > Q('.39')
    print("Rational lower on C", lower)


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def trits():
    # Test the stopped-word charge against each residue, with exact later-rank
    # averaging over extensions. Each tuple has (rank, gain, remainder, root).
    trials = overlap = 0
    for s in map(Q, ('1.01', '1.5', '1.51', '2.2', '3', '4.25', '7')):
        depth = 9
        grid = 3**depth
        lists = [[] for _ in range(grid)]
        stack = [(0, 0, Q(1), Q(0), 0)]
        while stack:
            n, t, z, r, x = stack.pop()
            if z >= s:
                x %= 3**n
                # Check from the reverse input formula and a forward orbit.
                start = (x+3**n+1-r)/z-1
                assert start.denominator == 1 and start > 0 and start % 2
                y = int(start)
                k = 0
                for _ in range(t):
                    k += y % 2
                    y = step(y)
                assert y == x+3**n and k == n
                for root in range(x, grid, 3**n):
                    lists[root].append((n, z/s, r/s))
                continue
            if n == depth:
                continue
            # Any continuation to the depth cutoff must fit this duration.
            for g in range(1, 2*depth-t+1):
                nz = z*3/2**g
                if nz*Q(3, 2)**(depth-n-1) < s:
                    break
                mod = grid
                nx = (x + 3**n*pow(2, -(t+g), mod)) % mod
                stack.append((n+1, t+g, nz, r+z*(1-Q(2, 2**g)), nx))
        zero = Q(0)
        charges = defaultdict(lambda: [0, zero, zero])
        for x, words in enumerate(lists):
            if not words:
                continue
            trials += 1
            overlap += len(words) > 1
            n0 = min(n for n, b, r in words)
            row = charges[n0, x % 3**n0]
            row[0] += 1
            for n, b, r in words:
                row[1] += b*b*max(zero, 1-r/3)
                f = 1-Q(7, 4)*max(zero, b-Q(5, 4))
                row[2] += b*b*max(zero, f-2*r/5)
        for (n, _), (size, full, sharp) in charges.items():
            assert size == 3**(depth-n)
            assert full <= size*Q(15, 4) and sharp < size*Q('2.654')
    assert overlap > 0
    print("Crossing roots and roots with competitors", trials, overlap)


def potential():
    # Exact seven-trit lower certificate for the mass of odd inputs.
    m = 3**7
    units = [x for x in range(m) if x % 3]
    edges = {}
    for x in units:
        edges[x] = []
        for v in (x, x+m, x+2*m):
            row = []
            for e in range(1, 13):
                y, rem = divmod(2**e*v-1, 3)
                if not rem and y % 3:
                    row.append((4**(12-e), y % m))
            assert len(row) == 4
            edges[x].append(row)

    def update(w):
        return {x: min(sum(a*w[y] for a, y in row) for row in rows)
                for x, rows in edges.items()}

    w = dict.fromkeys(units, 10**10)
    for _ in range(40):
        z = update(w)
        cap = max(z.values())
        w = {x: 10**10*y//cap for x, y in z.items()}
    z = update(w)
    assert min(w.values()) == 58564 and max(w.values()) == 10**10
    assert all(1000*z[x] >= 51*4**12*w[x] for x in units)
    print("Potential range", min(w.values()), max(w.values()))


def contacts(z, a, budget):
    """Reverse exactly a odds, stopping on the last, over finite ages."""
    todo = [(z, a, 0)]
    while todo:
        x, k, t = todo.pop()
        if not k:
            yield x, t
        elif t < budget:
            todo.append((2*x, k, t+1))
            if x % 3 == 2:
                todo.append(((2*x-1)//3, k-1, t+1))


def first_dates():
    # Scaled-down checks of (9), only when all arrivals have enough odds.
    tested = novel = lost = 0
    h, base = 8, 17
    for limit in (160, 512, 1300):
        direct = defaultdict(list)
        for y in range(1, limit+1):
            x, k = y, 0
            for n in range(base+h+1):
                direct[x].append((n, k))
                k += x % 2
                x = step(x)
        for p in range(3, 40, 2):
            z, a = p, 0
            for j in range(1, h+1):
                parent = z
                z, a = step(z), a+z % 2
                if j < 2:
                    continue
                cuts = {}
                for v, r in contacts(z, a, base+j):
                    x, k = v, 0
                    old = False
                    for i in range(r):
                        if i == r-1:
                            old = x % 2 == parent % 2
                            assert old == (x == parent)
                        k += x % 2
                        x = step(x)
                    assert (x, k) == (z, a) and v not in cuts and v % 2
                    cuts[v] = (r, old)
                for u in range(2, 43):
                    endpoint = p+2**h*u
                    earlier = False
                    for i in range(j):
                        earlier |= any(n <= base+i for n, k in direct.get(endpoint, []))
                        endpoint = step(endpoint)
                    arrivals = [k for n, k in direct.get(endpoint, []) if n <= base+j]
                    if any(k <= a for k in arrivals):
                        continue
                    tested += 1
                    events = set()
                    for v, (r, old) in cuts.items():
                        x = v + 2**(h+r-j)*u
                        if any(n <= base+j-r for n, k in direct.get(x, [])):
                            events.add(old)
                    assert bool(events) == bool(arrivals)
                    assert (True in events) == earlier
                    assert (events == {False}) == (bool(arrivals) and not earlier)
                    novel += events == {False}
                    lost += len(events) == 2
    print("Tested date/shift combinations, first, simultaneous old and new", tested, novel, lost)
    assert novel and lost


if __name__ == "__main__":
    assert __debug__
    constants()
    trits()
    potential()
    first_dates()
