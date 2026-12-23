"""Word counts at the original cutoff and in short intervals.

All comparisons in the two finite certificates use integers or fractions.
The conditional translated-interval estimate is not an input to either.
"""
from fractions import Fraction as F


# Increments of the required odd count, from the first step to the last.
RISES = ("00100011010110110011101011"
         "01011011010110101101101100"
         "11101011011011001110101110"
         "01110101110011101101101110")


def word_count(rises):
    """Count all 0/1 words meeting every lower bound on prefix counts."""
    # Entry j counts words with exactly j more odds than required.
    row = [1]
    for digit in rises:
        if digit not in "01":
            raise ValueError("expected threshold increases of zero or one")
        row = [a+b for a, b in zip([0]+row, row+[0])][int(digit):]
    return sum(row)


def weight(j):
    k = j.bit_length()-1
    return (1 << k)*(k+1)*(k+2)


def relaxed_rule(n, L, entry):
    """Return the small-input exception cutoff and the relaxed mask."""
    if n < 1 or not isinstance(L, int) or L <= 1:
        raise ValueError("positive width and integer L above one required")

    def bound(i, j):
        return L**3*weight(j)*(i+1 if entry else 1)

    # Integer ceiling of the cube root, including the case of equality.
    value = bound(n, n)
    R = 1 << ((value.bit_length()+2)//3)
    lo = 0
    while R-lo > 1:
        mid = (lo+R)//2
        if mid**3 < value:
            lo = mid
        else:
            R = mid

    # The first step is odd. One more odd always suffices at the next
    # date, since it multiplies the left/right ratio by at most 8/27.
    rises = ["1"]
    j = 1
    for i in range(2, n+1):
        need = 8**i*n**3 >= 27**j*(n+1)**3*bound(i, j)
        j += need
        rises.append("1" if need else "0")
    return n*n*R, "".join(rises)


def interval_cap(n, L, entry):
    """Upper bound on scoring representatives in any 2**n consecutive sites."""
    small, rises = relaxed_rule(n, L, entry)
    return (small+1)//2 + word_count(rises)


def entry_cap(t, j):
    """Possible source labels at fixed time, odd count and destination."""
    return 1+(t+j)//2


def first_failure(rises):
    """Correction and label costs before applying the product allowance."""
    t = j = 0
    correction = cost = F(0)
    for i, digit in enumerate(rises, 1):
        correction += F(2**(i-1), 3**(j+1))
        if digit == "1":
            cost += entry_cap(t, j)*F(27**j, 8**i)
            t = i
            j += 1
    return correction, cost


def peak_certificate():
    """Check the implication for m <= 2**72 and M <= 41/20."""
    assert len(RISES) == 104
    words = word_count(RISES)
    allowance = F("1.000001")
    correction, cost = first_failure(RISES)
    assert correction < 951 and 1+correction/2**105 < allowance
    eta = allowance**3*cost
    gamma = F(20, 41)-F(21, 410)-3*eta
    lower, upper = F(".3811"), F(".008")
    assert words == 162202708832699892071740723488
    assert words < upper*2**104
    assert eta < F(".018483") and gamma > lower
    # On [1,3/2] the only possible interior extremum is a maximum.
    for s in (F(1), F(3, 2)):
        assert lower*s**3-(s-F(1, 2))**3 > 32*upper
    assert lower*F(3, 2)**2/32 > upper*F(8, 3)
    return words, correction, eta, gamma


def interval_table():
    for n, limits in (
            (72, (".033422", ".047993", ".060825", ".083835")),
            (128, (".003338", ".005023", ".007683", ".010325")),
            (256, (".000022525", ".000033451", ".000059704", ".000090650")),
            (512, ("1.476e-9", "2.427e-9", "4.992e-9", "7.780e-9"))):
        caps = [interval_cap(n, L, entry) for entry in (False, True) for L in (8, 16)]
        assert all(v < F(u)*2**n for v, u in zip(caps, limits))
        yield n, caps


if __name__ == "__main__":
    for width, bounds in interval_table():
        print("width, interval caps divided by 2**width",
              width, *[float(F(v, 2**width)) for v in bounds])
    W, A, eta, gamma = peak_certificate()
    print("admissible words, correction, label cost, surviving count per C",
          W, float(A), float(eta), float(gamma))
