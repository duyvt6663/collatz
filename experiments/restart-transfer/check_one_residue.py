"""Verify the affine identities in OneResidue.md on full integer progressions."""

# Two paths in each row. Read strings from left to right.
EVEN = [
    ("Sq+t", "+qS"),
    ("Tq+t", "++S"),
    ("qSq+t", "+++qS"),
]

# Source m runs through the discarded half of the preceding class.
TABLE = [
    (8, 3, 24, [
        ("QtqqST-qq+", "tstqqSSST"),
        ("q+tssqqqS", "Tqq+tsq+t"),
        ("q+tssqTq", "Sqq+tss"),
    ]),
    (16, 11, 144, [
        ("q+tssq+T", "Tqq+tss"),
        ("QsqTSqqqq+tss", "tsq+tssqTqSS"),
        ("q+tssqTq", "Sqq+tss"),
        ("q+tqqSS", "TqSqq+t"),
        ("QsqTSTqq+tss", "qSqq+tssQQT"),
        ("q+tssqTq", "Sqq+tss"),
        ("q+tssq+T", "Tqq+tss"),
        ("QsqTSqSqq+", "tsqTqqSST"),
        ("q+tssqTq", "Sqq+tss"),
    ]),
    (32, 11, 288, [
        ("q+tsqq+tqqSS", "TqqSqqqq+tss"),
        ("q+tssqTq", "Sqq+tss"),
        ("q+tssstqqSS", "qSqq+tssQ+t"),
        ("q+tqqSS", "TqSqq+t"),
        ("q+tssqTq", "Sqq+tss"),
        ("q+tssstqqSS", "qSqq+tssQ+t"),
        ("q+tqqSqq+tssQ", "TqTqqq+tssstq"),
        ("q+tssqTq", "Sqq+tss"),
        ("q+tssstqqSS", "qSqq+tssQ+t"),
    ]),
]

# (a,b) always denotes a*t+b, t >= 0.
def exact(a, b, d):
    assert a % d == b % d == 0
    return a//d, b//d


def path(a, b, word, modulus=1, residue=0):
    for letter in word:
        if letter == "q":
            a, b = 4*a, 4*b-1
        elif letter == "Q":
            a, b = exact(a, b+1, 4)
        elif letter == "t":
            a, b = exact(3*a, 3*b, 2)
        elif letter == "T":
            a, b = exact(2*a, 2*b, 3)
        elif letter == "s":
            a, b = exact(3*a, 3*b+1, 4)
        elif letter == "S":
            a, b = exact(4*a, 4*b-1, 3)
        else:
            assert letter in "+-"
            if letter == "-":
                a, b = exact(a, b, 2)
            assert a % modulus == 0 and b % modulus == residue
            if letter == "+":
                a, b = 2*a, 2*b
        assert a > 0 and b > 0
    return a, b


# For odd n, compare c(n) and c(2n+1) using odd tripling.
ODD = [
    ("tDtd", "ttD"),
    ("ttd", "+tD"),
    ("tdd", "T+t"),
    ("ttd", "+tD"),
    ("tDtd", "ttD"),
    ("tdd", "T+t"),
    ("tddddT-ttt", "++ttDDTdTd"),
    ("ttd", "+tD"),
    ("tdd", "T+t"),
    ("ttd", "+tD"),
    ("tddddddT-ttt", "dT+++ttDDTdTd"),
    ("ttd", "+tD"),
]


def odd_path(a, b, word):
    for letter in word:
        if letter == "d":
            a, b = 2*a, 2*b
        elif letter == "D":
            a, b = exact(a, b, 2)
        elif letter == "t":
            assert a % 2 == 0 and b % 2
            a, b = exact(3*a, 3*b+1, 2)
        elif letter == "T":
            a, b = exact(2*a, 2*b-1, 3)
            assert a % 2 == 0 and b % 2
        else:
            assert letter in "+-"
            if letter == "-":
                a, b = exact(a, b, 3)
            assert a % 2 == 0 and b % 2
            if letter == "+":
                a, b = 3*a, 3*b
        assert a > 0 and b > 0
    return a, b


def check():
    assert len(EVEN) == 3
    for b, (left, right) in enumerate(EVEN):
        assert path(6, 2*b+1, left) == path(9, 3*b+1, right)
    print("Even-index unit gaps checked on all three classes")
    old, rem = 4, 3
    for modulus, residue, step, pairs in TABLE:
        assert modulus == 2*old and residue % old == rem
        discarded = (residue+old) % modulus
        starts = range(discarded, step, modulus)
        assert len(pairs) == len(starts) and step % modulus == 0
        for b, (left, right) in zip(starts, pairs):
            assert path(step, b, left, modulus, residue) == path(
                2*step, 2*b, right, modulus, residue)
        old, rem = modulus, residue
        print("Retain", residue, "mod", modulus, "using", len(pairs), "identities")
    assert old == 32 and rem == 11
    assert 12*old == 384 and 12*rem-4 == 128
    assert len(ODD) == 12
    for b, (left, right) in zip(range(1, 24, 2), ODD):
        assert "+" not in left and "-" not in right
        assert odd_path(24, b, left) == odd_path(48, 2*b+1, right)
    print("Odd tripling with one sign checked on all 12 classes")


if __name__ == "__main__":
    assert __debug__
    check()
