"""Integer and rational checks for the component charge bound. Python 3.9+."""

from fractions import Fraction as Q
from itertools import product
from functools import lru_cache


def charge_table(B):
    """After n steps survivors[n] counts strict positives. weights[n] is 6^n E[w_n]."""
    two = [1 << j for j in range(B + 1)]
    three = [3**j for j in range(B + 1)]
    pos, neg = [1], [1]
    survivors = [1]
    weights = [0]
    pieces = []
    for n in range(1, B + 1):
        for k, count in enumerate(neg, 1):
            if count and three[k] > two[n]:
                pieces.append((n, k, count * (three[k] - two[n])))
        pos, neg = ([0] + pos + [0], [0] + neg + [0])
        pos = [pos[k] + pos[k + 1] if three[k] > two[n] else 0 for k in range(n + 1)]
        neg = [neg[k] + neg[k + 1] if three[k] < two[n] else 0 for k in range(n + 1)]
        survivors.append(sum(pos))
        weights.append(sum(A * three[n - k] * survivors[n - t] for t, k, A in pieces))
    return survivors, weights, pieces


def word_check(survivors, weights, B=14):
    for b in range(1, B + 1):
        count = mass = 0
        for bits in product([0, 1], repeat=b):
            odds, weight = 0, 3**b
            for j, bit in enumerate(bits, 1):
                odds += bit
                weight = min(weight, 3**b - (1 << j) * 3 ** (b - odds))
            if weight > 0:
                count += 1
                mass += weight
        assert (count, mass) == (survivors[b], weights[b])
    print("All parity words through length", B, "agree.")


@lru_cache(None)
def dyadic_factor(a):
    return sum(Q(1, j) for j in range(1 << a, 2 << a))


def bound_tables(B=1024):
    counts, weights, pieces = charge_table(B)
    word_check(counts, weights)
    assert 3**63 < 2**100
    rho = Q(967, 1000)
    r = Q(17, 10)
    assert ((1 + r) / (2 * rho)) ** 100 < r**63
    tail = rho ** (B + 1) / (1 - rho)
    print("Tail of unweighted probabilities <", upper(tail, 18))
    base, uniform, optimal = [None] * (B + 1), [None] * (B + 1), [None] * (B + 1)
    plain = [Q(c, 1 << b) for b, c in enumerate(counts)]
    charge = [Q(c, 6**b) for b, c in enumerate(weights)]
    base[B] = tail + plain[B]
    optimal[B] = uniform[B] = tail / 3 + charge[B]
    for k in range(B - 1, 0, -1):
        base[k] = base[k + 1] + plain[k]
        uniform[k] = uniform[k + 1] + charge[k]
        optimal[k] = optimal[k + 1] + min(
            dyadic_factor(a) * charge[k - a] for a in range(min(k, 8))
        )
    for k in [1, 10, 20, 40, 50, 60, 70, 71, 72, 80, 100, 128, 256]:
        print(
            "f =",
            k,
            "plain",
            upper(base[k]),
            "w_k",
            upper(uniform[k]),
            "optimized",
            upper(optimal[k]),
        )
    return base, uniform, optimal, counts, pieces


def upper(q, n=12):
    a = (q.numerator * 10**n + q.denominator - 1) // q.denominator
    return f"{a // 10**n}.{a % 10**n:0{n}d}"


def below_cost(f, counts, pieces, depth):
    """Cap blocks by 2^(f-depth) points. Each block is [lo, U), c = F/U."""
    F = 1 << f
    U = F
    cutoff = (2 * F + 2) // 3
    cost = Q(0)
    while U > cutoff:
        b = min(f - depth, (U - cutoff).bit_length() - 1)
        if b == 0:
            cost += Q(1, F)
        else:
            # A = q * (3^k - 2^t) and c = F/U.
            for t, k, A in pieces:
                if t > b:
                    break
                v = U * (3**k) - (F << t)
                if v > 0:
                    q = A // (3**k - (1 << t))
                    cost += Q(q * v * counts[b - t], F * U * 3**k)
        U -= 1 << b
    return cost


def check_below(f, tables):
    _, _, _, counts, pieces = tables
    F = 1 << f
    for depth in range(min(f, 8)):
        U = F
        cutoff = (2 * F + 2) // 3
        direct = Q(0)
        while U > cutoff:
            b = min(f - depth, (U - cutoff).bit_length() - 1)
            if b == 0:
                direct += Q(1, F)
            else:
                for x in range(U - (1 << b), U):
                    y = x
                    m = Q(3, 2)
                    power = 1
                    for j in range(1, b + 1):
                        if y & 1:
                            power *= 3
                            y = (3 * y + 1) // 2
                        else:
                            y //= 2
                        m = min(m, Q(power, 1 << j))
                    direct += max(0, 1 - Q(F, U) / m) / F if m > Q(F, U) else 0
            U -= 1 << b
        assert direct == below_cost(f, counts, pieces, depth)


def capped(f, tables):
    base, uniform, optimal, counts, pieces = tables
    F = 1 << f
    below, depth = min((below_cost(f, counts, pieces, d), d) for d in range(min(f, 8)))
    # Errors above F and below F respectively.
    error = Q(2 * (f + 1), 3 * F) + Q(f, 6 * F)
    result = optimal[f] + below + error
    print(
        "Capped f =",
        f,
        "upper",
        upper(result),
        "below",
        upper(below),
        "depth",
        depth,
        "error",
        upper(error, 22),
    )
    return result


def check_small_starts(f):
    # Induction by descent, with an explicit step cap to detect any failure.
    for x in range(2, 1 << f):
        z = x
        for _ in range(1000):
            z = (3 * z + 1) // 2 if z & 1 else z // 2
            if z < x:
                break
        else:
            raise AssertionError(x)
    print("All starts 2 <= x < 2^%d descend." % f)


if __name__ == "__main__":
    tables = bound_tables()
    for f in [20, 40, 60, 70, 71, 72, 80, 100, 128, 256]:
        capped(f, tables)
    for f in range(2, 13):
        check_below(f, tables)
    print("All shorter blocks through f = 12 agree with integer trajectories.")
    assert capped(71, tables) < Q(4495737921, 10**12)
    assert tables[2][71] + Q(144, 3 * (1 << 71)) < Q(4436998578, 10**12)
    check_small_starts(20)
    assert tables[2][20] + Q(42, 3 * (1 << 20)) < Q(79011, 10**6)
