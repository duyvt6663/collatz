"""N123 via forward odd-to-odd iteration on positive integer pairs."""
from collections import deque
from fractions import Fraction

from seeds import G, bits, follow, lift, rows

P, Q = 3**53, 1 << 84


def bounds():
    # Recover the additive constants from actual 84-step trajectories.
    samples = list(rows(G, 1))
    assert min(x for x, _, _ in samples) > 2**80
    assert all(follow(x, G[int(i)], endpoint=False) == y for x, y, i in samples)
    assert all(3**i > 1 << sum(G[6][:i]) for i in range(1, 54))
    cap = Fraction(max(Q*y-P*x for x, y, _ in samples), P-Q)
    limits = {}
    for a, gaps in enumerate(G):
        z = cap
        for j in reversed(range(len(gaps))):
            limits[a, j] = z.numerator, z.denominator
            z = ((1 << gaps[j])*z + 1)/3
        assert z <= cap
    return limits


def initial(limits, sign=1):
    for (a, i), (num, den) in limits.items():
        if G[a][i] != 2:
            continue
        # Actual odd x has a 2-gap predecessor. Test if its displaced
        # partner has a 1-gap predecessor. Choose x large for either sign.
        x = 6*(1+num//den) + sign
        assert (4*x-sign) % 3 == 0
        for c in range(0, (num-1)//den+1, 2):
            y = x + sign*c
            if (2*y-sign) % 3 == 0:
                yield a, i, 0, c


def advance(t, h, c, sign=1):
    """Return the new delay and signed displacement, or reject the edge."""
    x = 1 if t == 2 else 3
    if sign == -1:
        x = 8*(c+1)-x
    y = (x << h) + sign*c
    xx = (3*x+sign) >> t
    yy = 3*y+sign
    p = h+t
    while not yy & 1:
        yy >>= 1
        p -= 1
    if p < 0:
        return None
    q = sign*(yy - (xx << p))
    if q >= 0:
        return p, q
    return None


def explore(excluded=None, sign=1):
    limits = bounds()
    parent = dict.fromkeys(initial(limits, sign))
    queue = deque(parent)
    roots = len(parent)
    edges = targets = highest = 0
    first = None
    while queue:
        node = queue.popleft()
        a, i, h, c = node
        highest = max(highest, h)
        if h == c == 0:
            targets += 1
            if first is None:
                first = node
            continue  # A merger is terminal.
        j = (i+1) % len(G[a])
        for b in (range(len(G)) if j == 0 else (a,)):
            if not j and (a, b) == excluded:
                continue
            out = advance(G[b][j], h, c, sign)
            if out is None:
                continue
            p, q = out
            num, den = limits[b, j]
            if q*den >= num << p:
                continue
            edges += 1
            child = b, j, p, q
            if child not in parent:
                parent[child] = node
                queue.append(child)
    print("excluded", excluded, "roots", roots, "nodes", len(parent),
          "edges", edges, "max h", highest, "mergers", targets)
    path = []
    while first is not None:
        path.append(first)
        first = parent[first]
    return parent, path[::-1]


def witness(path, sign=1):
    u = tuple(G[a][i] for a, i, _, _ in path)
    v = (1,) + tuple(t+old[2]-new[2] for t, old, new in zip(u[1:], path, path[1:]))
    x, z, _, place = lift(0, 0, 1, 1, bits(u), sign)
    if not z & 1:
        x += place
    y, rem = divmod(2*((3*x+sign)//4 + sign*path[0][3])-sign, 3)
    assert rem == 0 and y > 0 and sum(u) == sum(v)+1
    end = follow(x, u, sign)
    assert end == follow(y, v, sign)
    print("positions", path[0][:2], "to", path[-1][:2])
    print("actual", ''.join(map(str, u)), sum(u), x)
    print("rival ", ''.join(map(str, v)), sum(v), y)
    print("end", end)
    return u, v, x, y, end


if __name__ == '__main__':
    nodes, path = explore()
    assert path
    witness(path)
    changes = {(a, b) for (a, i, *_), (b, j, *_) in zip(path, path[1:]) if j == 0}
    (bad,) = changes
    del nodes
    allowed, path = explore(bad)
    assert not path
