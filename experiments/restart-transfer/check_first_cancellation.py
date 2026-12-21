"""Exact weighted endpoints, including the two orientations at each merge."""
from bisect import bisect_right
from collections import Counter
from math import isqrt, lcm
from random import Random


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def run(x, n):
    for _ in range(n):
        x = step(x)
    return x


def push(row):
    ans = Counter()
    for x, w in row.items():
        ans[step(x)] += w
    return +ans


def forward(row, n):
    ans = Counter()
    for x, w in row.items():
        ans[run(x, n)] += w
    return +ans


def scaled_weights(n):
    # For X=2^n/3^(n/2), compute floor(Q log_3(x/X)) by shifting by 2Q.
    assert n % 2 == 0
    q = n*n
    a, b = 2**n, 3**(n//2)
    upper = (8*a-1)//b
    common = lcm(*range(1, upper+1))
    powers = [1]
    for _ in range(5*q):
        powers.append(powers[-1]*3)
    row = Counter()
    for x in range((a+8*b-1)//(8*b), upper+1):
        shifted = pow(x*b*9, q) >> (n*q)
        idx = bisect_right(powers, shifted)-1
        assert 0 <= idx < len(powers)-1 and powers[idx] <= shifted < powers[idx+1]
        j = abs(idx-2*q)
        if 2*j < 3*q:
            # Weight scaled by 8 Q^2 times the common denominator.
            shape = 6*q*q-8*j*j if 2*j <= q else (3*q-2*j)**2
            row[x] = shape*(common//x)
            assert row[x] > 0 and x*row[x] == shape*common
    return row


def check(old, now, steps, base=None, n=None):
    p, r = now-old, old-now
    matched, initial_p, initial_r = Counter(), p, r
    all_lost = at2 = signs = pairs = 0
    for m in range(1, steps+1):
        f, g = push(p), push(r)
        lost = f & g
        matched = push(matched)+lost
        last, current = old, now
        old, now = push(old), push(now)
        if base is not None and m in {1, steps//2, steps}:
            assert old == forward(base, n+m)
            assert now == forward(base, n+m+1)
        assert now-old == f-lost and old-now == g-lost
        assert sum(p.values())-sum((now-old).values()) == sum(lost.values())
        if current[1] >= last[1] and now[2] >= old[2]:
            assert lost[2] == max(0, last[4]-current[4])
            signs += 1
        for dest, w in lost.items():
            assert dest % 3 == 2
            u, v = (2*dest-1)//3, 2*dest
            assert step(u) == step(v) == dest and v == 3*u+1
            assert (p[u] and r[v]) or (r[u] and p[v])
            assert w == min(p[u]+p[v], r[u]+r[v])
            pairs += 1
        all_lost += sum(lost.values())
        at2 += lost[2]
        p, r = now-old, old-now
        if m in {1, steps//2, steps}:
            pp, rr = forward(initial_p, m), forward(initial_r, m)
            assert matched == pp & rr and pp == matched+p and rr == matched+r
            assert sum(matched.values()) == all_lost
    assert all_lost >= at2
    return signs, pairs, int(all_lost > at2), int(at2 > 0)


def main():
    rng = Random(5637)
    for x in range(1, 1000):
        assert step(x) == step(3*x+1) if x % 2 else step(x) == x//2
    arbitrary = [0]*4
    for _ in range(80):
        a, b = (Counter({i: rng.randrange(31) for i in range(1, 181)}) for _ in range(2))
        out = check(a, b, 23)
        arbitrary = [k+l for k, l in zip(arbitrary, out)]
    total = [0]*4
    for n in (8, 12, 16, 20, 26, 32, 36):
        base = scaled_weights(n)
        initial = forward(base, n)
        out = check(initial, push(initial), 8*isqrt(n)+4, base, n)
        total = [k+l for k, l in zip(total, out)]
    assert all(arbitrary) and all(total)
    print("Sign checks, new meeting locations, tests with loss away from 2 and at 2")
    print("Actual weighted lists", total, "arbitrary finite masses", arbitrary)


if __name__ == "__main__":
    main()
