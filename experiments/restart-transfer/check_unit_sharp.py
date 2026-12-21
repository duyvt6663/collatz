"""Exact checks for the 29-site obstruction in UnitSharp.md.

The last run is symbolic. No giant power, full orbit or suffix is built.
"""

from fractions import Fraction


def local_data():
    factors = [9] * 28 + [3]
    digits = [1] * 14 + [-7] + [1] * 12 + [-5]
    multipliers = [1]
    for f in factors:
        multipliers.append(f * multipliers[-1])
    a = [Fraction(4, 9)]
    q = [4]
    for i, d in enumerate(digits):
        a.append((8 * a[-1] + d) / factors[i + 1])
        q.append(8 * q[-1] + d * multipliers[i + 1])
        assert 0 < a[-1] < 1
        assert q[-1] == a[-1] * multipliers[i + 2]
        assert q[-1] % 3
    assert a[14] > Fraction(7, 8)
    assert 0 < a[15] < Fraction(1, 9)
    assert a[27] > Fraction(5, 8)
    assert multipliers[-1] == 3**57 and q[-1] % 9 == 4
    return multipliers, a, q


def representatives(limit, multipliers, a, q):
    # Track the actual t_i. No assumption on the signs or size of epsilon_i.
    possible = {b for b in range(-limit, limit + 1) if (b - 4) % 9 == 0}
    for i in range(28):
        possible = {
            8 * t + b * multipliers[i + 1]
            for t in possible
            for b in range(-limit, limit + 1)
            if (8 * t + b * multipliers[i + 1] - q[i + 1]) % multipliers[i + 2] == 0
        }
        if limit == 7 and i < 27:
            assert possible
            eps = {a[i + 1] - Fraction(t, multipliers[i + 2]) for t in possible}
            assert all(e.denominator == 1 for e in eps)
            if i < 14:
                assert eps == {0, 1}
            else:
                assert max(eps) <= 0
    target = q[28] - multipliers[29]
    assert Fraction(target, multipliers[29]) == a[28] - 1
    return target in possible


def modular_checks(m, q):
    z = m - q
    assert 0 < z < m and (2 * q) % 9 == 8
    order = 2 * 3**55
    assert order == 2 * (m // 9)
    assert pow(8, order, m) == 1
    assert pow(8, order // 2, m) != 1 and pow(8, order // 3, m) != 1
    # Model 8^s modulo 27M by the inverse of 2q, which is -1 modulo 9.
    # The same order argument at 27M ensures it is a power of eight.
    modulus = 27 * m
    assert pow(8, 27 * order, modulus) == 1
    assert pow(8, 27 * order // 2, modulus) != 1
    assert pow(8, 27 * order // 3, modulus) != 1
    base = pow(2 * q, -1, modulus)
    assert base % 9 == 8
    unit = (pow(8, order, modulus) - 1) // m
    assert unit % 3
    y0 = (1 + 2 * base * z) // m
    starts = set()
    for j in range(27):
        power = base * pow(8, j * order, modulus) % modulus
        assert (2 * power * q - 1) % m == 0
        y, rem = divmod(1 + 2 * power * z, m)
        assert rem == 0 and y > 0 and y % 2
        assert (y - y0 - 2 * base * z * unit * j) % 27 == 0
        starts.add((8**28 * y) % 27)
    assert starts == set(range(27))


def main():
    multipliers, a, q = local_data()
    assert not representatives(7, multipliers, a, q)
    assert representatives(8, multipliers, a, q)
    modular_checks(multipliers[29], q[28])
    print("29 local fractions verified. Bound 7 fails, bound 8 reaches the target.")
    print("Orders modulo M and 27M verified. All 27 starting residues attained.")


if __name__ == "__main__":
    main()
