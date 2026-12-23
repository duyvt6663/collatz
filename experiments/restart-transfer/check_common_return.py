"""Verify integral lifting, count shifts and finite packing for CommonReturn."""
from itertools import product


def short(x, n):
    odds = 0
    for _ in range(n):
        bit = x & 1
        x = ((1 + 2*bit)*x + bit) // 2
        odds += bit
    return x, odds


def project(x, m, ell, binary, ternary, dst, jump):
    # Start from x + jump/3. Keep the s-bit residue of x and the
    # specified ternary destination class, choosing the lower lift.
    v = x % binary
    r = v + binary * (((dst-v)*pow(binary, -1, ternary)) % ternary)
    z = (3**m*(3*x + jump)) // (3 << ell)
    y = z - ((z-r) % (binary*ternary))
    assert y % binary == v and y % ternary == dst
    assert y <= z < y + binary*ternary
    return y


def lifting():
    h, s = 2, 3
    binary, ternary = 2**s, 3**(3*h//2)
    words = 0
    affine = 0
    for m, ell, shift, dest in product((1, 3), (1, 3, 5), (0, 113), (1, 17)):
        W = s+ell+4
        y_counts = [0]*(1 << (W-ell))
        for k in range(1 << W):
            x = (1 << 52) + 13 + k*ternary
            y = project(x, m, ell, binary, ternary, dest, shift)
            y_counts[y % len(y_counts)] += 1
            x2 = x + (1 << W)*ternary
            y2 = project(x2, m, ell, binary, ternary, dest, shift)
            assert y2-y == 3**m*(1 << (W-ell))*ternary
            for a, e, b in ((0, 1, -1), (3, -1, 4)):
                z, c = short(3**a*(y+e)+b, W-ell)
                z2, c2 = short(3**a*(y2+e)+b, W-ell)
                assert c == c2
                assert z2-z == 3**(m+a+c)*ternary
                affine += 1
        assert min(y_counts) == max(y_counts) == 1 << ell
        words += len(y_counts)
    return words, affine


def pack():
    checks = 0
    # No repeated start at distance <= d+1 in any binary word
    # whose prescribed pattern is a zero then d+1 ones.
    for d in range(1, 6):
        for row in product((0, 1), repeat=2*d+3):
            indices = [k for k in range(d+2) if row[k:k+d+2] == (0,)+(1,)*(d+1)]
            assert len(indices) <= 1
            checks += 1
    return checks


if __name__ == "__main__":
    assert __debug__
    print("Uniform output residues and affine lifts", *lifting())
    print("Packing tests", pack())
