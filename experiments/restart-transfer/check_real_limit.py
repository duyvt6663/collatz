"""Exact finite controls for the real series in RealLimit.md."""
from fractions import Fraction as Q


def check(seed, rows, prefix=""):
    t = seed
    ones = bits = zeros = 0
    s = Q(0)
    q = Q(1)
    upper = Q(5)
    tail = ""
    for i in range(rows + len(prefix)):
        old, prev, before = t, s, q
        a = prefix[i] == "A" if i < len(prefix) else t >= Q(-11, 3)
        for bit in "1" if a else "110":
            if bit == "1":
                ones += 1
                s -= Q(1 << bits, 3**ones)
                t = (3*t + 1)/2
            else:
                zeros += 1
                t /= 2
            bits += 1
            tail = (tail + bit)[-3:]
            assert tail.count("0") <= 1 and 3*ones >= 2*bits
            assert -10 <= t <= -1
            if seed.denominator == 2:
                assert t.denominator == 1 << (bits + 1)
            if prefix == "AB":
                if bits in (1, 5):
                    assert t == Q(-23, 11)
                if bits == 4:
                    assert t == seed and s == Q(-19, 27)
                if bits == 8:
                    assert t == Q(-103, 22)
                if bits >= 8:
                    assert t.denominator == 11 << (bits - 7)
            q = Q(1 << bits, 3**ones)
            assert s + q*t == seed and seed < s <= prev
            assert s.denominator % 2 == 1
        assert -5 <= t <= -1
        assert t == ((3*old+1)/2 if a else (9*old+5)/8)
        assert q == before * (Q(2, 3) if a else Q(8, 9))
        assert prev - s == before * (Q(1, 3) if a else Q(5, 9))
        upper *= Q(8, 9)
        assert abs(s - seed) <= upper
    return bits, ones, zeros


if __name__ == "__main__":
    n, h, b = check(Q(-5, 2), 1024)
    print(f"-5/2: 1024 blocks, {n} bits, {h} ones, {b} zeros")
    for j in range(13):
        check(Q(-15+j, 3), 64)
    print("13 seeds including endpoints and the branch boundary: 64 blocks each")
    n, h, b = check(Q(-19, 11), 1024, prefix="AB")
    print(f"-19/11: AB + 1024 blocks, {n} bits, {h} ones, {b} zeros")
