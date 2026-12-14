"""Run with python3 replay.py. Exact integer enumeration and ternary lifting."""

def forward(x):
    return (3*x+1)//2 if x%2 else x//2


def first(X, k):
    # states counts odds at fixed depth. costs covers maximizers only.
    states = {X: 0}
    costs = {X: 0}
    minima = [0]
    for n in range(1, 4*k+1):
        old = states
        states = {2*y: v for y, v in old.items()}
        states.update({(2*y-1)//3: v+1 for y, v in old.items() if y%3 == 2})
        best = max(states.values())
        costs = {x: costs.get(forward(x), 1+minima[-1])
                 for x, v in states.items() if v == best}
        minima.append(min(costs.values()))
        if best == k:
            return n, costs, minima
    raise AssertionError("not a ternary unit")


def force(X, k):
    D, costs, _ = first(X, k)
    routes = [(y, 2**D) for y in costs]
    j = k
    while routes:
        d = min(range(3), key=lambda d: sum((y+d*m)%3 != 0 for y, m in routes))
        X += d * 3**j
        j += 1
        surviving = []
        for y, m in routes:
            z = y+d*m
            if z%3:
                t = 3-z%3
                surviving.append((((z << t)-1)//3, m << t))
        routes = surviving
    assert j <= 8*k
    return X, j, D


def main():
    X, k = 2, 1
    boundaries = []
    for _ in range(12):
        X, k, D = force(X, k)
        boundaries.append(D)
    N, costs, minima = first(X, k)
    boundaries.append(N)
    assert (X, k, N, minima[-1]) == (8034710, 15, 33, 12)
    assert all(minima[b] > minima[a] for a,b in zip(boundaries, boundaries[1:]))
    print("X, k, depth, min switches", X, k, N, minima[-1])
    print("depth boundaries", boundaries)
    print("minima by depth", minima)
    R = 60
    y = min(costs)
    q = (-1-y)*pow(2**N, -1, 3**R) % 3**R
    X += q*3**k
    y += q*2**N
    assert 3**R > 2**(N+R)
    seed = (y+1)//3**R * 2**R - 1
    x, odds = seed, 0
    for i in range(1, R+N+1):
        odds += x%2
        x = forward(x)
        assert 3**odds > 2**i
        if i == R:
            assert (x, odds) == (y, R)
    assert (x, odds) == (X, R+k)
    print("extended seed and endpoint", seed, X)


if __name__ == "__main__":
    main()
