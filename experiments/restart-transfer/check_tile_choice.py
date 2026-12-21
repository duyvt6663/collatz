"""Exact shortcut lifts and binomial difference kernels. No label assumptions."""
from collections import Counter
from math import comb


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def run(x, t):
    count = 0
    for _ in range(t):
        count += x % 2
        x = step(x)
    return x, count


def check_prefix():
    # At h=6 the base orbits enter the same two-cycle one date apart.
    assert run(1, 6) == (1, 3) and run(3, 6) == (2, 3)
    assert run(1, 2) == (1, 1) and run(2, 2) == (2, 1)
    checked = 0
    for h in range(6, 66, 2):
        q, c = h//2, 3**(h//2)
        for p in (*range(1, 33), 63, 127):
            m = 1 << p
            root = (-pow(c, -1, m)) % m
            for lift in (0, 1, 2, 13):
                a = root + m*lift
                u = 1 + (a << h)
                y = 1 + c*a
                assert u % 4 == 1 and y % m == 0
                assert run(u, h) == (y, q)
                assert run(3*u, h) == (2+3*c*a, q) == (3*y-1, q)
                X = y//m
                assert run(u, h+p) == (X, q)
                assert run(3*u, h+p) == (3**(p+1)*X-1, q+p)
                checked += 1
    print(checked, "explicit prefix lifts at both dates")


def check_padding():
    # Alternate construction, based on periodic negative representatives.
    assert run(-19, 30) == (-7, 19) and run(-57, 30) == (-1, 19)
    assert run(-7, 3) == (-7, 2) and run(-1, 3) == (-1, 3)
    checks = lifts = 0
    for k in range(10, 51):
        g, t = k-9, 3*k
        u = (1 << t)-19
        x, a = run(u, t)
        y, b = run(3*u, t)
        assert (a, b, a+b-t) == (2*k-1, 3*k-11, 2*k-12)
        for i in range(201):
            gap = 1+b-a
            assert gap in (g, g+1) and abs(a+b-t) <= 2*k
            assert max(abs(2*a-t), abs(2*b-t)) <= 3*k
            assert u % 4 == 1 and 0 < u < (1 << t)
            if i % 20 == 0:
                for high in (0, 1, 7):
                    v = u + (high << t)
                    assert run(v, t) == (x + high*3**a, a)
                    assert run(3*v, t) == (y + high*3**(b+1), b)
                    lifts += 1
            if i == 200:
                break
            same = x % 2 == y % 2
            want = int(a+b < t) if same else int(gap == g+1)
            bit = x % 2 ^ want
            u += bit << t
            x, y = x + bit*3**a, y + bit*3**(b+1)
            assert (x % 2, y % 2) == (want, want if same else 1-want)
            a, b = a + x % 2, b + y % 2
            x, y, t = step(x), step(y), t+1
            checks += 1
    print(checks, "greedy steps and", lifts, "direct padding lift comparisons")


def check_kernel():
    # Multiply through by g*2**(t-r). Compare every coefficient of f
    # (all point-indicator profiles), then test three concrete profiles.
    identities = indicators = profiles = 0
    for r in (7, 12, 23, 48):
        for t in range(r+1, r+34):
            pmf = [comb(t-r, j) for j in range(t-r+1)]
            for a in (0, r//2, r):
                for g in (1, 2, 3, 8, 17):
                    left, weights = Counter(), Counter()
                    for j, mass in enumerate(pmf):
                        left[a+j+g] += mass
                        left[a+j] -= mass
                        for i in range(g):
                            weights[a+j+i] += mass
                    assert sum(weights.values()) == g*(1 << (t-r))
                    for ell in range(a, a+t-r+g+1):
                        assert left[ell] == weights[ell-1]-weights[ell]
                        indicators += 1
                    identities += 1
                    for f in (lambda z: z % 2, lambda z: int(z >= t//2),
                              lambda z: z*z-7*z):
                        lhs = sum(p*(f(a+j+g)-f(a+j)) for j,p in enumerate(pmf))
                        rhs = sum(p*(f(ell+1)-f(ell)) for ell,p in weights.items())
                        assert lhs == rhs
                        profiles += 1
    print(identities, "kernels,", indicators, "point indicators and",
          profiles, "profile comparisons")


if __name__ == "__main__":
    assert __debug__
    check_prefix()
    check_padding()
    check_kernel()
