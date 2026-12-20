"""Independent integer checks. Samples do not establish the universal statement."""
from collections import Counter
from statistics import median


def step(x):
    return x//2 if not x % 2 else (3*x+1)//2


def path(x, n):
    result = [x]
    for _ in range(n):
        result.append(step(result[-1]))
    return result


def v3(u):
    assert u > 0
    count = 0
    while u % 3 == 0:
        u //= 3
        count += 1
    return count


def later_dip(z, cap=20000):
    assert z >= 54000 and z % 36 in (17, 29)
    threshold = 12*v3(z+1)
    x, score = z, 0
    for n in range(1, cap+1):
        score += 2 if x % 2 else -3
        x = step(x)
        if n == 2:
            assert x < z and score == -1
        if n >= threshold and score <= 0:
            return n
    raise AssertionError(("No qualifying dip within finite sample budget", z))


def solve_crt(a, b, c):
    # 2**a * u = c mod 3**b and 3**a * u = 1 mod 2**a.
    A, B = 2**a, 3**b
    r = (c * pow(A, -1, B)) % B
    s = pow(3**a, -1, A)
    u = r + B*((s-r)*pow(B, -1, A) % A)
    assert (A*u-c) % B == (3**a*u-1) % A == 0
    return A*u-1


def delayed(a):
    y = solve_crt(a, 3, 23)
    assert y % 27 == 22 and y % 4 == 3
    z = (4*y-1)//3
    p = (8*y-5)//9
    assert step(p) == z and p < y < z < 36*4**a
    assert p % 4 == 3 and p % 3 and z % 36 == 29 and v3(z+1) == 1
    states = path(z, 2*a+2)
    assert states[2] == y and min(states[:a+3]) > p and states[-1] < p
    s = 0
    crossing = None
    for n, value in enumerate(states[:-1], 1):
        s += 2 if value % 2 else -3
        if s <= -2:
            crossing = n
            break
    assert crossing == a+3+2*a//3
    assert later_dip(z) == a+2+(2*a+1)//3
    drop = next(i for i, v in enumerate(states) if v < p)
    assert drop <= crossing
    return p, z, y, drop, crossing


def check_safe(a):
    m = solve_crt(a, 3*a, 2)
    assert m % 27 == 1 and m % 4 == 3 and m < 108**a
    states = path(m, 2*a)
    assert all(x < y for x, y in zip(states[:a], states[1:]))
    assert states[-1] < m
    for z in states[:a+1]:
        for r in range(1, m.bit_length()):
            power = 3**r
            for b in range(r):
                u, rem = divmod((z << b)+1, power)
                if rem == 0:
                    rival = (u << r)-1
                    assert rival >= m or rival % 3 == 0
    return m


def check_range(limit=1_000_000):
    for residue in (17, 29):
        dips = []
        for z in range(54000+residue, limit, 36):
            r = v3(z+1)
            assert (r == 1) == (residue == 29)
            n = later_dip(z)
            dips.append((n,z))
        max_n = max(n for n,_ in dips)
        first = min(z for n,z in dips if n == max_n)
        print(f"z ≡ {residue} mod 36, 54000 ≤ z < {limit}: {len(dips)} cases, median first qualifying date {median(n for n,_ in dips):g}, latest {max_n} at z={first}.")
    counts = Counter()
    for m in range(36003, limit, 4):
        if m % 3 == 0:
            continue
        z, r = m, 0
        while z % 4 == 3:
            z, r = step(z), r+1
        assert z % 36 in (17,29) and 1 <= r <= v3(z+1)
        n = later_dip(z)
        states = path(m,r+n)
        assert 401*sum(x % 2 for x in states[:-1]) <= 253*(r+n)
        assert min(states) < m
        counts[r] += 1
    print(f"All {sum(counts.values())} eligible m below {limit} dropped within the certified time. Largest initial r was {max(counts)}.")


if __name__ == "__main__":
    assert __debug__, "Run without -O so assertions are active."
    assert 108001**253 < 2**401 * 36000**253
    assert 2*108001**15 <= 2**25 * 36000**15
    assert 2*108001**70 <= 2**112 * 36000**70
    assert 2*108001**(253*1302) <= 2**(401*1302)*36000**(253*1302)
    assert [n for n in range(1,12) if 401*(1+3*n//5)>253*(n+1)] == [2,5,10]
    print("Exact integer comparisons passed. The one-step exceptions are 2, 5, 10.")
    check_range()
    for a in (16,17,21,32,64,128):
        p,z,y,d,n = delayed(a)
        print(f"Delayed family a={a}, z={z}, first later dip at {later_dip(z)}, first score ≤ -2 at {n}, first drop below p at {d}.")
        if a == 16:
            print(f"a=16 starts p={p}, z={z}, y={y}.")
    for a in (16,17,21,32):
        print(f"All inverse blocks passed the finite test during the first {a} rises for m={check_safe(a)}.")
    print("All independent checks passed.")
