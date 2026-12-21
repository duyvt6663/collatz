"""Exact checks for localizing ordinary shortcut predecessors to 31 mod 72.

Here K = 2^3000, epsilon = 1/16. All bounds use integer comparisons.
The large exponents are checked as lengths of runs of even inputs.
"""

K = 1 << 3000
J = 256
MOD = 729
EXP = {pow(2, e, MOD): e for e in range(3, 489)}
assert len(EXP) == 486 and set(EXP) == {r for r in range(MOD) if r % 3}


def split(n):
    h = (n & -n).bit_length()-1
    return h, n >> h


def odd_step(x):
    """One odd input to T, followed by all available even inputs."""
    assert x > 0 and x % 2
    return split(3*x+1)


def prefix(n):
    a, u = split(n)
    if u % 3:
        b, v = 0, u
    else:
        b, v = odd_step(u)
    assert v % 2 and v % 3 and (v << (a+b)) <= 4*n
    return a, b, v


def prior(t, low):
    assert t % 2 and t % 3
    for h in range(low, low+6):
        x, rem = divmod((t << h)-1, 3)
        if not rem and x % 3:
            assert x % 2
            return h, x
    raise AssertionError("no odd unit in six consecutive inverse choices")


def locate(w):
    # 49*K/12 < 2^H*w/(81*3^j) < 50*K/12.
    scale = 81*K
    for j in range(J+1):
        H = ((49*scale)//(12*w)).bit_length()
        if (12*w << H) < 50*scale:
            assert H and (12*w << (H-1)) <= 49*scale < (12*w << H)
            return j, H
        scale *= 3
    raise AssertionError("sample outside tested rotation net")


def bridge(W, gap):
    assert W % 2 and W % 3 and gap >= 489
    A = W << gap
    e = EXP[(A-381) % MOD]
    z, rem = divmod(A-(1 << e)-57, 81)
    assert rem == 0 and z > 0 and z % 72 == 31
    h1, y = odd_step(z)
    h2, y = odd_step(y)
    h3, y = odd_step(y)
    assert h1 == h2 == 1 and h3 == e-2 and 3*y+1 == W << (gap-e)
    h4, y = odd_step(y)
    assert h4 == gap-e and y == W
    return z, e


def encode(n):
    a, b, v = prefix(n)
    h1, w1 = prior(v, 6*(a//6)+1)
    h2, w = prior(w1, 6*(b//6)+1)
    assert 9*w <= (1 << 14)*n
    j, H = locate(w)
    D, W = 0, w
    for _ in range(j):
        h, W = prior(W, 20)
        D += h
    assert (2**20-j)*(w << D) <= (W*3**j << 20) <= (w << (D+20))
    z, e = bridge(W, H-D)
    x = (z+5)//4
    assert x % 18 == 9 and K < x and 16*x <= 17*K and z == 4*x-5

    # Decode using only z and the side index j. This also checks that
    # the constructed orbit passes through W, w and the input's first unit.
    y = z
    for _ in range(4+j):
        _, y = odd_step(y)
    assert y == w
    g2, y = odd_step(y)
    g1, y = odd_step(y)
    assert (g1, g2, y) == (h1, h2, v)
    assert (g1-1)//6 == a//6 and (g2-1)//6 == b//6
    return z, j, e, H-D, a, b


def main():
    # For each residue e, realize it in an actual bridge, with W odd.
    exponents = set()
    for W in range(1, 2*MOD, 2):
        if W % 3:
            _, e = bridge(W, 489)
            exponents.add(e)
    assert exponents == set(range(3, 489))

    inputs = set(range(1, 4097))
    # Force long even runs both before and after a multiple of three.
    for a in (0, 1, 5, 6, 59, 157, 383):
        for b in (1, 2, 5, 6, 7, 89, 251, 384):
            v = pow(2, -b, 9)
            v += 9*(1-v%2)
            u = ((v << b)-1)//3
            assert u % 3 == 0 and u % 2 and prefix(u << a) == (a, b, v)
            inputs.add(u << a)
    # When v=11, the two groups (u,b)=(11,0),(117,5) share their
    # first unit, encoded exponents and final output for 0<=a<=5.
    groups, by_index = {}, {}
    js, es, gaps = set(), set(), []
    for n in sorted(inputs):
        z, j, e, gap, a, b = encode(n)
        js.add(j)
        es.add(e)
        gaps.append(gap)
        groups.setdefault(z, []).append(n)
        labels = by_index.setdefault((z, j), set())
        assert (a % 6, b % 6) not in labels
        labels.add((a % 6, b % 6))
    assert max(map(len, by_index.values())) <= 36
    assert max(map(len, groups.values())) <= 36*(J+1)
    forced = {u << a for u in (11, 117) for a in range(6)}
    assert any(forced <= set(group) for group in groups.values())
    print("Localization:", len(inputs), "inputs,", len(groups), "outputs,",
          sum(len(g)>1 for g in groups.values()), "shared outputs,",
          "maximum multiplicity", max(map(len, groups.values())))
    print("All", len(exponents), "bridge exponents,", len(es),
          "seen in localization, maximum j", max(js), "minimum H-D", min(gaps))


def exponent(unit, digits, minimum):
    # Lift the exponent one ternary digit at a time.
    e = minimum if pow(2, minimum, 3) == unit % 3 else minimum+1
    modulus, period = 3, 2
    for _ in range(1, digits):
        modulus *= 3
        e = next(t for t in (e, e+period, e+2*period)
                 if pow(2, t, modulus) == unit % modulus)
        period *= 3
    assert minimum <= e < minimum+period
    return e


def prescribed_words():
    from itertools import product
    total, count = 0, 0
    for length in range(1, 5):
        for rest in product("AB", repeat=length-1):
            word = "A"+"".join(rest)
            bits = "".join("1" if r == "A" else "110" for r in word)+"11"
            k, d = bits.count("1"), len(bits)
            C = 0
            for i, bit in enumerate(bits):
                if bit == "1":
                    C = 3*C+(1 << i)
            count += 1
            for W in (1, 5, 7, 11, 101, 245, 997):
                G = d+3+2*3**(k+2)+100
                A = W << G
                e = exponent(A-3*C-4*3**(k+1), k+3, d+3)
                z, r = divmod(A-(1 << e)-3*C, 3**(k+1))
                assert r == 0 and z % 72 == 31 and z > 0
                assert 100*z*3**(k+1) > 99*A
                x = (z+5)//4
                assert x % 18 == 9
                for row in word:
                    if row == "A":
                        assert x % 2
                        x = (3*x-1)//2
                    else:
                        assert x % 8 == 0
                        x = 9*(x//8)
                assert x % 8 == 2
                y = z
                for bit in bits:
                    assert y % 2 == int(bit)
                    y = (3*y+1)//2 if bit == "1" else y//2
                assert y == 9*x-10 and y % 8 == 0
                y = z
                for _ in range(k+1):
                    _, y = odd_step(y)
                assert y == W
                total += 1
    print("Prescribed prefixes", count, "exact stops and recoveries", total)


if __name__ == "__main__":
    main()
    prescribed_words()
