"""Two exact finite obstructions. All logarithmic thresholds use integer powers."""
from itertools import product


def ceil_div(a, b):
    return (a+b-1)//b


def place(low, high, a, m, b, n):
    z = a + m*((b-a)*pow(m, -1, n) % n)
    z += m*n*ceil_div(low-z, m*n)
    assert low <= z <= high and z % m == a % m and z % n == b % n
    return z


def block(x, h):
    assert (x-1) % 2**h == 0
    z = 1+3**h*((x-1) >> h)
    assert z % 8 == 0
    return 9*(z//8)


def delete(entries, ratio):
    entries = sorted(entries)
    lo = biggest = 0
    for i, x in enumerate(entries):
        while x > ratio*entries[lo]:
            lo += 1
        biggest = max(biggest, i-lo+1)
    return len(entries)-biggest


def prescribed(t, n, left, right):
    k, top, ratio = 1 << (320*t), 1 << (512*t), 1 << (3*t)
    # Least a with (3/2)^a >= ratio, then one extra A.
    a = 0
    while 3**a < ratio << a:
        a += 1
    a += 1
    runs = list(left)+[a]+list(right)
    # All multiples of nine at the start. Push the progression
    # once per whole run by solving for its unique low bits.
    b, s = 9, 9
    for h in runs:
        d = 2**h
        # Conditions x=1+d*u, 3^h*u = -1 mod 8.
        v = 1-d*pow(3**h, -1, 8)
        t0 = ((v-b)*pow(s, -1, 8*d)) % (8*d)
        b = block(b+s*t0, h)
        s *= 9*3**h
    assert s == 3**(2+sum(h+2 for h in runs))
    res = 1+(pow(3, n, 4) << n)
    y = place(7*top//8, 15*top//16, b, s, res, 1 << (n+2))
    assert y % 18 == 9 and (3*y-1)//2 > top
    # Closed form for n odd steps and a forbidden state.
    assert (y-1) % (1 << n) == 0
    assert (1+3**n*((y-1) >> n)) % 4 == 2
    x = y
    path = [y]
    for h in reversed(runs):
        assert x % 9 == 0
        u, r = divmod(8*(x//9)-1, 3**h)
        assert r == 0
        prev = 1+(u << h)
        assert prev % 18 == 9 and k < prev < x and block(prev, h) == x
        path.append(prev)
        x = prev
    path.reverse()
    assert path[len(left)+1] > ratio*path[len(left)]
    rem = delete(path, ratio)
    assert rem >= min(len(left), len(right))+1
    return len(path), rem


def grid(t, h, E, r):
    k, top, ratio = 1 << (320*t), 1 << (512*t), 1 << (3*t)
    Q, P = 9*3**h-8*2**h, 9*(3**h-2**h)
    e0, d0 = h+2, h+3
    N = d0*r
    factor = 3**E << N
    H = place(ceil_div(Q*(7*top//8)-P, factor), (Q*(15*top//16)-P)//factor,
              -P*pow(factor, -1, Q), Q, (2*Q-P)*pow(3, E+r*e0, 4), 4)
    y = (P+factor*H)//Q
    assert 7*top//8 <= y <= 15*top//16
    assert Q*y == P+factor*H and y % 18 == 9 and (3*y-1)//2 > top
    entries, genuine = set(), set()
    for a in range(0, E-1, 2):
        for b in range((E-2-a)//2+1):
            e, d = a+2*b, a+3*b
            if d % (2*d0) or (3**e-2**d) % Q:
                continue
            moves = d//d0
            x, rem = divmod(P+(3**(E-e)*H << (N+d)), Q)
            assert rem == 0 and k < x <= y and x % 18 == 9
            assert x == ceil_div(y << d, 3**e) == 1+(((y-1) << d)//3**e)
            assert x not in entries
            entries.add(x)
            z = x
            reaches = False
            for j in range(r+moves+1):
                reaches |= z == y
                if j < r+moves:
                    z = block(z, h)
            assert z % 4 == 2
            assert reaches == (a == h*b)
            if reaches:
                genuine.add(x)
    assert y in genuine
    return (len(entries), delete(entries, ratio), len(genuine), delete(genuine, ratio))


if __name__ == "__main__":
    tests = 0
    for bits in product((1, 2), repeat=8):
        prescribed(1, 320, bits[:4], bits[4:])
        tests += 1
    print("Prescribed histories:", tests)
    print("log2 K, depth, genuine returns, least after deletion")
    for t in (25, 50, 100):
        n = (157*320*t)//100
        bits = [1+(j.bit_count() % 2) for j in range(t//10)]
        print(320*t, n, *prescribed(t, n, bits, bits[::-1]))
    print("log2 K, h, depth, grid, after deletion, true in grid, after deletion")
    for t, h, E, r in [(1, 1, 200, 32), (2, 1, 400, 64), (3, 1, 600, 96),
                        (1, 2, 200, 32), (1, 3, 200, 24)]:
        print(320*t, h, (h+1)*r, *grid(t, h, E, r))
