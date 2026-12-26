"""Outward arithmetic for the half-bit-length obstruction.

Use python3 -I -B outlets.py. All assertions use integers or fractions.
The lower bound on the length concerns the observed graph only.
"""
from fractions import Fraction as F


def mirror(limit):
    """Odd bases of the negative inverse, grouped by the number of halvings."""
    yield 1, 0
    stack = [(2, 1)]
    while stack:
        b, r = stack.pop()
        assert 1 < b <= 2**r
        if b%2:
            yield b, r
        if r < limit:
            stack.append((2*b, r+1))
        if b%3 == 1:
            stack.append(((2*b+1)//3, r))


def short_bound(R=20):
    """Expected weight conditional on n = 96 modulo 729.

    At a fixed trit depth the next valid gap depends on a power of 2
    modulo 3**depth. Round its tail up using the largest preceding value.
    """
    rho, g = F(353554, 10**6), F(1837118, 10**6)
    assert rho*rho > F(1, 8) and g*g > F(27, 8)
    factor = g/(3*(1-rho))
    assert factor/(1-factor) < 18
    scale = 10**12
    old = [18*scale]
    for _ in range(6):
        d = 3*len(old)
        # First 24 possible even gaps, with the rest bounded geometrically.
        charge = [0]*d
        for a in range(24):
            q = g*rho**a
            for y in range(d):
                v = ((y << (a+1))-1) % d
                if not v%3:
                    num = q.numerator*(scale+old[v//3])
                    charge[y] += -(-num//q.denominator)
        tail = g*rho**24*(scale+max(old))/(1-rho)
        err = -(-tail.numerator//tail.denominator)
        old = [z+err for z in charge]
    assert len(old) == 729
    by_power = [0]*(R+1)
    count = 0
    for b, r in mirror(R):
        by_power[r] += old[((97 << r)-b) % 729]
        count += 1
    initial = sum(F(s, scale)*rho**r for r, s in enumerate(by_power))
    # Each residue occurs at most 2**(r-1)/729 + 1 times among odd bases.
    tail = F(sum(old), scale)*(
        (2*rho)**(R+1)/(1458*(1-2*rho)) + rho**(R+1)/(1-rho))
    return count, initial, tail


def long_bound():
    """Check contraction with exponent 27/20 and H=floor(0.523 q)."""
    rho = F(392293, 10**6)
    assert rho**20 > F(1, 2**27)
    # (3/2)**((27/20)*523) < (3*(1-2**(-27/20)))**477
    assert F(3, 2)**(27*523) < (3*(1-rho))**(20*477)
    assert F(1504, 1000)**3 < 4


def forward(x, length):
    values = [x]
    for _ in range(length):
        x = (3*x+1)//2 if x%2 else x//2
        values.append(x)
    return values


def example_75():
    """All heights, all paths of length at most 75, and a rigorous tail."""
    from collections import Counter

    n = 2**71+14*2**38-1
    assert n%729 == 96 and (n+1)%2**38 == 0
    path = forward(n, 477)
    assert path.index(1) == 477
    assert next(i for i, v in enumerate(path) if v < n) == 124
    z = path[38]
    assert z+1 == 3**38*((n+1) >> 38)
    Z = 501*path[1]//500
    # Enumerate all words with at most 26 even steps. This also checks
    # that the only low paths have no even steps.
    stack = [(z, 0, 0)]
    counts = Counter()
    low = []
    nodes = 0
    while stack:
        v, j, r = stack.pop()
        nodes += 1
        if v <= Z:
            low.append((v, j, r))
        if j > 38:
            counts[j-38, r] += 1
        if j+r < 75:
            if r < 26:
                stack.append((2*v, j, r+1))
            if v%3 == 2:
                stack.append(((2*v-1)//3, j+1, r))
    assert sorted(low) == [(n, 38, 0), (path[1], 37, 0)]
    assert nodes == 2210296 and sum(counts.values()) == 556773
    assert max(k for k, _ in counts) <= 24
    # Scale of an extra path with k more odd steps and r even steps
    # is 2**r * (2/3)**k. Its initial value is at least .999*n*scale.
    assert F(3, 2)**37 < F(n, 1000)
    assert F(999, 1000)*2**27*F(2, 3)**10*n > Z
    finite = sum(c*c*F(27, 8)**k/8**r for (k, r), c in counts.items())
    tail = sum(F(27, 8)**k/2**r for k in range(1, 38)
               for r in range(27, 38-k))
    ratio = (finite+tail)*F(1000, 999)**3
    assert ratio < F(1709, 100000)
    return n, z, nodes, ratio


def isolated_chain(chain, H):
    """Exclude all first contacts from outside the chain through horizon H."""
    assert len(chain) == H+2
    Z = 501*chain[1]//500
    assert min(chain[2:]) > Z and len(set(chain)) == len(chain)
    limits = [((Z+1)*3**r >> r)-1 for r in range(H+1)]
    nodes = 0
    for i, z in enumerate(chain):
        # First contact with this vertex must arrive on an edge outside
        # the displayed path. The previous vertex itself is tested earlier.
        todo = []
        if not i or chain[i-1]%2:
            todo.append((2*z, H-1))
        if z%3 == 2 and (not i or not chain[i-1]%2):
            todo.append(((2*z-1)//3, H-1))
        while todo:
            v, r = todo.pop()
            if v > limits[r]:
                continue
            nodes += 1
            assert v > Z
            if r:
                todo.append((2*v, r-1))
                if v%3 == 2:
                    todo.append(((2*v-1)//3, r-1))
    return nodes


def example_72():
    """Complete first-contact check of a 72-bit path, including its tip."""
    n = 2**72-1
    path = forward(n, 600)
    assert path.index(1) == 600
    assert next(i for i, v in enumerate(path) if v < n) == 268
    assert path[72]+1 == 3**72 and path[74]*4 == path[72]
    nodes = isolated_chain(path[:74], 72)
    assert nodes == 621034
    y = (n-1)//2
    assert forward(y, 73)[-1] == path[74]
    assert 8*y**3 < n**3
    return n, nodes, y


def example_97():
    """A single halving after the first rise, isolated past the bit length."""
    n = 2516477982266928136191
    path = forward(n, 512)
    assert n.bit_length() == 72 and (n+1) % 2**47 == 2**46
    assert path[46] % 4 == 2
    assert path.index(1) == 512
    assert next(i for i, v in enumerate(path) if v < n) == 313
    chain = path[:99]
    assert all(i*n**3 < v**3 for i, v in enumerate(sorted(chain)[1:], 2))
    odd = 0
    for i, v in enumerate(chain[:-1], 1):
        odd += v%2
        assert 3**odd > 2**i
    assert odd == 85
    nodes = isolated_chain(chain, 97)
    assert nodes == 21296630
    return n, nodes


if __name__ == '__main__':
    long_bound()
    n, a, b = short_bound()
    assert n == 1676 and a+b < F(481, 1000)
    print('bases checked', n)
    print('short expectation upper, finite part and tail', float(a), float(b), float(a+b))
    n, z, nodes, ratio = example_75()
    print('age 75, start, endpoint, words through 26 evens, extra ratio',
          n, z, nodes, float(ratio))
    print('age 72, start, branches after pruning, smaller contact at 73',
          *example_72())
    print('age 97, start, branches after pruning', *example_97())
