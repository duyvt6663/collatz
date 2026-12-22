"""Check exponents, ballot construction and first-label lower family."""
from math import comb


def margins():
    #  .970 < H(.6) < .971, H(.605) < .969.
    t = 3**600*2**400
    assert 2**970*t < 5**1000 < 2**971*t
    assert 200**1000 < 2**969*121**605*79**395
    assert 973*31 > 30*1000
    assert 605*317*101 < 973*200*100
    assert 973*2-1000 < 949 and 973*9655 < 949*10000
    #  E_{.60} (3^B/2)^(1/8) < 1.
    assert 3*1000**8 < 1148**8
    assert 2*1000+3*1148 < 5*1090
    assert 1090**8 < 2*1000**8


def multiplier():
    # Sum the tilted weights before any asymptotic estimates.
    tests = 0
    for n in range(1, 32):
        for i in range(n+1):
            assert sum(comb(i, k)*3**k*2**(i-k) for k in range(i+1)) == 5**i
            tests += 1
    return tests


def high_word(n, x):
    score = 0
    for _ in range(n):
        score += 5*(x % 2)-3
        if score <= 0:
            return None
        x = (3*x+1)//2 if x % 2 else x//2
    return score


def high_counts(n):
    d = {0: 1}
    for _ in range(n):
        out = {}
        for s, m in d.items():
            for a in (s+2, s-3):
                if a > 0:
                    out[a] = out.get(a, 0)+m
        d = out
    return d


def lower():
    tests = shells = 0
    for n in range(8, 151):
        k = (3*n+4)//5+3
        d = high_counts(n)
        assert n*d[5*k-3*n] >= comb(n, k)
    for Y in (833, 950, 1024, 1303, 2049, 4000, 6045, 9075, 15000,
              16384, 20167, 32768, 50018, 65539):
        b = (2*Y//3-1).bit_length()-1
        left = (2*Y+1)//3
        n = b-1
        k = (3*n+4)//5+3
        excess = 5*k-3*n
        accepted = set()
        for u in range(left, left+2**b):
            if u % 2 != 1:
                continue
            y = (3*u+1)//2
            assert Y <= y < 2*Y and y % 3 == 2
            assert y.bit_length()-1 <= n+4
            if high_word(n, y) == excess:
                assert high_word(y.bit_length()-1, y)
                assert y % 2 == 1
                accepted.add(y)
        assert len(accepted) == high_counts(n)[excess]
        tests += len(accepted)
        shells += 1
    return tests, shells


if __name__ == "__main__":
    margins()
    print("tilted totals", multiplier())
    print("forced labels and shells", lower())
