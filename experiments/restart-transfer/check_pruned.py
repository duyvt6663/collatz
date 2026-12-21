"""Integer checks for the moving-root test in Pruned.md."""

from fractions import Fraction
from functools import lru_cache


def floor_root(n, degree):
    lo = 0
    hi = 1 << ((n.bit_length()+degree-1)//degree)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**degree > n:
            hi = mid
        else:
            lo = mid
    return lo


def children(v):
    for j in range(1, 15):
        x = v << j
        if x % 9 in (4, 7):
            yield j, (x-1)//3


def generate():
    # Regenerate smaller weights locally for these tests.
    # No import of a separate Lean checkout or data file is needed.
    D, M = 10**6, 3**7
    coeff = [floor_root((81*D**5) >> (4*j), 5) for j in range(15)]
    for j in range(1, 15):
        assert (coeff[j]**5 << (4*j)) <= 81*D**5
    lifts = {r: [[(coeff[j], u % M) for j, u in children(t)]
                 for t in (r, r+M, r+2*M)]
             for r in range(M) if r % 3}
    w = {r: 1 for r in lifts}
    for step in range(200):
        z = {r: min(sum(c*w[i] for c, i in row) for row in rows)
             for r, rows in lifts.items()}
        if all(z[r] >= D*w[r] for r in w):
            assert min(w.values()) >= 2000 and max(w.values()) <= 72000
            print("Certificate:", 3*len(w), "lifts,", step,
                  "rounds, weight range", min(w.values()), max(w.values()))
            return w
        m = max(z.values())
        w = {r: (72000*t+m//2)//m for r, t in z.items()}
    raise AssertionError("no certificate")


def long_child(v, start):
    j = next(j for j in range(start, start+6) if (v << j) % 9 == 4)
    return j, ((v << j)-1)//3


def odd(v):
    t = 3*v+1
    return t//(t & -t)


def place(x, Y):
    # For epsilon=1 the first six rotation phases suffice.
    for j in range(6):
        scale = 81*(3**j)*Y
        H = ((4*scale)//(3*x)).bit_length()
        if (3*x << H) < 5*scale:
            break
    assert 4*scale < (3*x << H) < 5*scale
    W, D = x, 0
    for _ in range(j):
        s, W = long_child(W, 12)
        D += s
    G = H-D
    assert G >= 510
    A = W << G
    e = EXP[(A-381) % 729]
    z, rem = divmod(A-(1 << e)-57, 81)
    assert rem == 0 and z % 576 == 535 and Y < z <= 2*Y
    t = z
    for _ in range(j+4):
        t = odd(t)
    assert t == x
    return z, j


EXP = {pow(2, e, 729): e for e in range(6, 492)}
assert len(EXP) == 486


def sample(N, hbits, w, initial=1):
    Y, h, X = 1 << N, 1 << hbits, 1 << (N-620)
    beta = Fraction(4*N-5*hbits, 5*(N-hbits))
    r = beta*5/4
    assert X > 2*h and Fraction(3, 5) <= beta <= Fraction(4, 5)
    assert beta*(N-hbits)+hbits == Fraction(4*N, 5)
    d = 4*beta.denominator
    a, b = int(d*beta), int(d*r)
    assert a == d*beta and b == d*r

    @lru_cache(None)
    def capacity(v):
        q = (v**a << (50*d))
        t = w[v % (3**7)]**b
        m = 1+floor_root((q-1)//t, d)
        assert (m-1)**d*t < q <= m**d*t
        return Fraction(1, m)

    outputs, leaves = set(), set()
    count, full, single, depth = 0, 0, 0, 0
    for v in range(h, h+18):
        if not (v % 2 and v % 3):
            continue
        paths = [(v, initial*capacity(v), 0)]
        frontier = Fraction(0)
        while paths:
            x, qx, k = paths.pop()
            p = capacity(x)
            assert qx <= p <= qx*(1 << 30)
            if x >= X:
                assert x <= (X << 20)
                count += 1
                leaves.add(x)
                depth = max(depth, k)
                frontier += qx
                z, _ = place(x, Y)
                outputs.add(z)
                continue
            long = long_child(x, 15)[1]
            a0 = capacity(long)
            assert p <= (1 << 22)*a0 and 2*a0 <= p
            if qx <= a0:
                paths.append((long, qx, k+1))
                single += 1
            else:
                row = [u for _, u in children(x)]+[long]
                assert len(set(row)) == len(row)
                assert all(odd(u) == x for u in row)
                s = sum(capacity(u) for u in row)
                assert p <= s <= 256*p
                paths.extend((u, qx*capacity(u)/s, k+1) for u in row)
                full += 1
        assert frontier == initial*capacity(v)
    print("log2 Y =", N, "beta =", beta, "initial share", initial, "visits at crossing", count,
          "distinct", len(leaves), "localized", len(outputs), "branches",
          full, "single", single, "max depth", depth)


if __name__ == "__main__":
    W = generate()
    sample(780, 156, W)
    sample(780, 156, W, Fraction(1, 1 << 30))
