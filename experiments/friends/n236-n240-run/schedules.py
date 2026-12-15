"""Reduced exact tests for N236 and N231. Run with the published lattice binary."""
from math import comb
from pathlib import Path
from subprocess import check_output
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def survives(word, horizon):
    # Solve the whole affine congruence once, then use actual shortcut arithmetic.
    c, m = 0, 1
    for j, bit in enumerate(word):
        if bit == "1":
            c = 3*c + (1 << j)
            m *= 3
    modulus = 1 << len(word)
    x = (-c * pow(m, -1, modulus)) % modulus or modulus
    y = x
    alive = x > 1
    for i, bit in enumerate(word):
        assert y % 2 == int(bit)
        y = (3*y+1)//2 if y % 2 else y//2
        if i < horizon and y < x:
            alive = False
    return x if alive else None


def counts(last):
    # N236 (2), using whole-word binomial tails, independent of parity lifting.
    P, B, R = [1], [0], {}
    for a in range(1, last+1):
        B.append(sum(comb(a, i) for i in range(a+1) if 3**i > 2**a))
        p, rem = divmod(sum(B[i]*P[a-i] for i in range(1, a+1)), a)
        assert not rem
        P.append(p)
        divisors = [d for d in R if a % d == 0]
        R[a] = p - sum(R[d] for d in divisors)
        if a >= 2:
            yield a, p, (a-1)*p-sum(R[d]*(a//d-2) for d in divisors)


def check_schedules():
    print("a P G counts at 3a-3, 3a-2, 3a-1, 3a, T=3")
    for a, p, g in counts(12):
        sizes = list(range(3*a-3, 3*a+1)) + [6*a]
        starts = {n: set() for n in sizes}
        for mask in range(1 << a):
            w = format(mask, f"0{a}b")
            for split in range(1, a):
                u, v = w[:split], w[split:]
                full = w + u*2 + v*2 + u*3 + v*3
                for n in sizes:
                    # Check the truncated problem with survival through a only.
                    x = survives(full[:n], n if n in (3*a, 6*a) else a)
                    if x is not None:
                        starts[n].add(x)
        row = [len(starts[n]) for n in sizes]
        print(a, p, g, *row)
        assert row[1:] == [g]*4
        assert a == 2 or row[0] < g
    totals = [0]*3
    for a, p, g in counts(40):
        totals[0] += p
        totals[1] += p*(a-1)
        totals[2] += g
    print("N237 totals from generating function", *totals)


def check_lattice(binary, last=10):
    # Generate *all* densities, including those excluded in the production run.
    lines = check_output([str(Path(binary).resolve()), "2", str(last), "32", "dump"],
                         text=True).splitlines()
    observed = {}
    for line in lines:
        if line.startswith("case "):
            a, l, u, h, z, w, d = map(int, line.split()[1:])
            assert (a, l, u, h) not in observed
            observed[a, l, u, h] = z, w, d
    total, eligible = len(observed), 0
    for a in range(2, last+1):
        n, bound = 528*a, 2*3**a
        modulus = 1 << n
        s = 2*bound.bit_length()+64
        Q = 1 << s
        for l in range(1, a):
            for h in range(l+1):
                for k in range(a-l+1):
                    # Inverse affine composition at endpoint 0 with fixed points 0,1.
                    # Undo the V copies first, then the U copies.
                    pu = (1 << l)*pow(3, -h, modulus) % modulus
                    pv = (1 << (a-l))*pow(3, -k, modulus) % modulus
                    z = 0
                    for j in range(32, 0, -1):
                        for _ in range(j):
                            z = (1+pv*(z-1)) % modulus
                        for _ in range(j):
                            z = pu*z % modulus
                    w = z >> (n-s)
                    v, d = 0, Q
                    for _ in range(bound):
                        v += w
                        if v >= Q:
                            v -= Q
                        d = min(d, v, Q-v)
                    assert observed.pop((a, l, h+k, h)) == (z, w, d)
                    if 100*(h+k) >= 63*a:
                        eligible += 1
                        assert d > bound
                        assert ((d-bound) << (n//100)) >= (3**a << s)
    assert not observed
    print("N231 full residues, heads, brute minima", total, "eligible", eligible)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check_schedules()
    else:
        check_lattice(sys.argv[1])
