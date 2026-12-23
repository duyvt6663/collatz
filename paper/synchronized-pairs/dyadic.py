"""Exact checks for the dyadic comparison and the simple path bound.

Run with python3 -I -B dyadic.py. Only the printed approximations use floats.
The bound assumes a height floor. It does not verify convergence up to it.
"""
from bisect import bisect_left
from fractions import Fraction as Q
from math import isqrt


STRICT = Q(17, 50)
WEAK = Q(3, 8)
# Quadratic, linear and initial-run coefficients, then first analytic index.
ROWS = {
    STRICT: (Q(183, 40), Q(177, 40), 7, 21),
    WEAK: (Q(389, 100), Q(511, 100), 5, 13),
}
TAU = Q(5, 2)
RHO = Q(103, 100)
PATH_RATIO = Q('1.028')
FLOOR = 2**71
HEIGHT = 640
PRICE = Q(10, 3) + Q(1, 10**7)
WIDTH = 512
BINS = 128


def integer_moves(orbit):
    """Input control for tools/kill_test.py. Only checks the local inverse rules."""
    values = list(orbit.values)
    if orbit.cycle:
        values.append(values[0])
    for i, parity in enumerate(orbit.parity):
        x, y = values[i:i+2]
        if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 1:
            return False
        if parity:
            if y % 3 != 2 or (2*y-1)//3 != x:
                return False
        elif 2*y != x:
            return False
        # Exchanging OEE and EEO changes the start by exactly one.
        word = orbit.parity[i:i+3]
        if word == [1, 0, 0]:
            if x <= 1 or (x-1) % 4 or orbit.step((x-1)//4) != values[i+3]:
                return False
        if word == [0, 0, 1] and orbit.step(x+1) != 4*values[i+3]:
            return False
    return True


def list_cost(q, lost):
    """Minimum size of failed cells containing at least lost favorable starts."""
    if q == STRICT:
        return (50 * lost + 16) // 17
    if q == WEAK:
        return 8 * lost // 3 + (lost > 0)
    raise ValueError("unknown frequency test")


def check_integer_cost(q):
    a, b, f, first = ROWS[q]
    assert a + b == 9 and TAU >= 2
    h = 1 / ((1 - 2*q)**2 / f + (1 - q)**2 / 512 + q*q)
    margin = h - TAU*a / (TAU - 1)
    assert 4*a*margin*first**2 >= (TAU - 1)*b*b
    # The minimum over e lies at or to the left of n. Scale the
    # quadratic by a common denominator to keep the inner test integral.
    scale = 2000
    phi = [scale * (a*k*k + b*k) for k in range(2*first)]
    even = [TAU*x for x in phi]
    assert all(x.denominator == 1 for x in phi + even)
    phi, even = list(map(int, phi)), list(map(int, even))
    checks = 0
    minimum = None
    for n in range(first):
        for r in range(n+1):
            for j in range(n-r+1):
                d = 2*r + j + list_cost(q, n-r-j)
                cost = scale * (f*r*r + 512*j*j + d*d)
                for e in range(n+1):
                    slack = even[e] + cost - phi[n+e]
                    assert slack >= 0, (q, n, r, j, e)
                    if n + e:
                        minimum = slack if minimum is None else min(minimum, slack)
                    checks += 1
    assert minimum == 0
    if a > 4:
        # Extending to an arbitrary nonnegative number of exceptions.
        slope = 2*(a - 4)
        cutoff = 2 - slope/2
        assert cutoff == Q(57, 40)
        assert cutoff**2 / (4/(TAU*a) + Q(1, 500)) > a + 1
        assert 12 >= TAU*b/2 and TAU*cutoff/2 > Q('1.78')
        assert slope < Q('.78')*b and slope**2 < 4*b
    return checks


def cost(q, depth, rho):
    """Uniform dyadic cost for X >= 2^20, using the original test at every level."""
    _, _, f, _ = ROWS[q]
    w = Q(1, 11585) + Q(512, 262143)
    result = 9 * (TAU/8)**(depth+1)
    for i in range(depth+1):
        v = Q(3, 2) + Q(2**i, 2**21)
        z = max(v + Q(64 * 2**i, 2**20), (rho if i else 1)*v)
        result += (TAU/8)**i * (z**3 + v**3*(Q(f, 64) + 512*w*w))
    return result


def lower(q, depth, rho, mean, missing=0):
    """Bound on m plus the weighted deficit. missing is a lower bound on 1-K."""
    a, b, _, _ = ROWS[q]
    total = sum(TAU**i for i in range(depth+1))
    return (a + b/mean + missing - cost(q, depth, rho)) / (8*total)


def check_comparison():
    assert 11585**2 < 2**27
    assert Q(1, 512) / (1 - Q(1, 2**18)) == Q(512, 262143)
    assert cost(STRICT, 6, 1) < Q('5.458576')
    assert cost(WEAK, 6, 1) < Q('5.305211')
    wide = Q('1.04')
    assert cost(STRICT, 2, wide) < Q('5.737883')
    assert lower(STRICT, 2, wide, 4, Q(1, 5)) > Q('.001838')
    assert cost(STRICT, 3, wide) < Q('5.676399')
    assert lower(STRICT, 3, wide, 4) > 0
    for q, depth, ceiling in [
        (STRICT, 2, '5.693397'), (STRICT, 3, '5.628602'),
        (STRICT, 6, '5.600050'), (WEAK, 2, '5.544669'),
        (WEAK, 3, '5.476656'), (WEAK, 6, '5.446685'),
    ]:
        assert cost(q, depth, RHO) < Q(ceiling)
    assert lower(STRICT, 2, RHO, 4, Q(1, 5)) > Q('.002408')
    assert lower(STRICT, 3, RHO, 4) > Q('.000259')
    assert lower(STRICT, 6, RHO, Q('4.31')) > 0
    assert lower(WEAK, 2, RHO, 3) > Q('.000623')
    # R^2 = (2 rho/3)^3. Bound (1-R)/(1+R) without evaluating a root.
    gain = Q('.274')
    assert (1 - gain)**2 > (2*RHO/3)**3 * (1 + gain)**2
    for q, mean in [(STRICT, Q('4.375')), (WEAK, Q('3.335'))]:
        assert lower(q, 6, RHO, mean, gain/mean**2) > 0


def prefix_means(height):
    """E_m, indexed from 1. Counts continuations backwards on the rounded grid."""
    # Grid values are in units of 7 / WIDTH. The last index denotes overflow.
    grid = [j << a for a in range(32) for j in range(WIDTH, 2*WIDTH)]
    factor = Q(3*FLOOR + 1, 2*FLOOR)
    initial = []
    for i in range(BINS):
        value = (8 - i*PRICE/BINS)*factor
        if value >= 7:
            initial.append(bisect_left(grid, value*WIDTH/7))
    odd = [bisect_left(grid, (u + Q(WIDTH, 7))*factor) for u in grid]
    # Initially there is one empty continuation at every state.
    counts = [1] * (len(grid) + 1)
    means = [None]
    for m in range(1, height+1):
        means.append(PRICE * sum(counts[i] for i in initial) / (BINS << m))
        # Even steps kill the lowest row, and otherwise drop exactly one row.
        new = [counts[i] for i in odd]
        for i in range(WIDTH, len(grid)):
            new[i] += counts[i-WIDTH]
        new.append(1 << m)  # Both branches of overflow stay there.
        counts = new
    return means


def check_small_labels(q, rho):
    """Use one odd start and, in the refined strict row, two odd and one even."""
    refined = rho == PATH_RATIO
    assert refined or rho == RHO
    if refined and q == STRICT:
        a, tau, f, first = Q('4.5'), Q('2.34'), Q('6.28'), 29
        bounds = [(2, '4', '.00236'), (3, '5', '.000262'), (5, '5.5', '.000002')]
    elif q == STRICT:
        a, tau, f, first = Q('4.737'), Q('2.48'), Q('8.33'), 20
        bounds = [(2, '4', '.001819'), (4, '5', '.0000519'), (6, '5.22', '.00000038')]
    elif q == WEAK:
        a, tau, f, first = Q('3.635'), Q('2.19'), Q(5), 23
        bounds = [(1, '3', '.00648'), (4, '4', '.0000593'), (6, '4.08', '.000001')]
        if refined:
            bounds = [(6, '4.11', '.00000003')]
    else:
        raise ValueError("unknown frequency test")
    debit = int(refined and q == STRICT)
    triple = debit*Q(7, 4)
    c, b = Q(1+debit, 8), 10-a
    outer = a + c
    h = 1 / ((1 - 2*q)**2/f + q*q)
    d = tau*outer - a
    assert a <= 5 and d >= a
    assert 8*c >= 1 and 7*c >= triple and tau*debit >= triple
    assert (2*a-10)*3-1 <= -triple  # adding passes can remove the triple
    margin = h - tau*outer*a/d
    assert margin*first**2 >= tau*c*b*first/d + (tau-1)**2*b*b/(4*d)
    checks = 0
    minimum = None
    for n in range(first):
        for e in range(n+1+debit):
            k = n+e
            even = tau*(outer*e*e + b*e)
            base = even + int(k == 1 and e == 0) - a*k*k - b*k
            base += triple*(k == 3 and e == 1) - debit*(k == 1 and e == 1)
            for r in range(n+1):
                length = 2*r + list_cost(q, n-r)
                slack = base + f*r*r + length**2
                assert slack >= 0, (q, n, e, r)
                if k:
                    minimum = slack if minimum is None else min(minimum, slack)
                checks += 1
    assert minimum == 0

    # Round z^(3/2) up on a rational grid. The paper needs only X >= 2^20.
    scale = 10**14
    subtotal = 0
    for i in range(7):
        v = Q(3, 2) + Q(2**i, 2**21)
        z = max(v + Q(128 * 2**i, 2**20), (rho if i else 1)*v)
        root = Q(1 + isqrt(int(scale**2 * z**3)), scale)
        assert root**2 > z**3
        price = (root + Q(1, 32768))**2 + f*v**3/64 + c*rho**3
        subtotal += (tau/8)**i * price
        cap = subtotal + (outer+b+debit)*(tau/8)**(i+1)
        for depth, mean, mass in bounds:
            if depth == i:
                multiplier = (11+debit)*sum(tau**j for j in range(i+1))
                assert outer + b/Q(mean) - cap > multiplier*Q(mass)
    if refined:
        assert cap < Q('5.744751' if q == STRICT else '5.308594')
    else:
        assert cap < Q('5.868583' if q == STRICT else '5.317767')
    return checks


def check_path_bound():
    assert 8 - Q(14*FLOOR, 3*FLOOR + 1) < PRICE
    # Positive series for log(2) with the remaining terms bounded geometrically.
    z = Q(1, 3)
    series = sum(2*z**j/j for j in range(1, 17, 2))
    log_hi = Q('.693148')
    assert series + 2*z**17/(17*(1-z*z)) < log_hi
    c = Q(2, 3)*log_hi
    means = prefix_means(HEIGHT)
    assert all(means[m] >= means[m+1] >= 0 for m in range(1, HEIGHT))
    main = (Q(1, 512) + 2*c)*means[61] + c*sum(means[71:HEIGHT-2])
    # The tail uses 3^(1/3) and ((1+sqrt(3))^2/8)^(1/3).
    scale, rate = Q('1.443'), Q('.9772')
    assert scale**3 > 3
    assert 4*rate**3 > 2 and (4*rate**3 - 2)**2 > 3
    tail = 2*PRICE*(Q(HEIGHT + 2, 2**HEIGHT) + scale*rate**(HEIGHT+1)/(1-rate))
    edge = ((HEIGHT + 1)*PRICE + 8) / FLOOR
    assert main < Q('.080691') and tail < Q('.000161')
    assert main + tail + edge < Q('.081')
    assert 1 / (1 - Q('.081')/3) < PATH_RATIO < RHO
    return main, tail, edge


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    for threshold in ROWS:
        checked = check_integer_cost(threshold)
        print(f"{threshold}   {checked:,} integer cases   minimum slack 0")
    main, tail, edge = check_path_bound()
    print(f"Odd reciprocal upper {float(main + tail + edge):.12f}   product < {PATH_RATIO}")
    check_comparison()
    print("Peak bounds and chain estimates checked.")
    for threshold in ROWS:
        checked = check_small_labels(threshold, RHO)
        print(f"{threshold}   {checked:,} cases with one-element labels   minimum slack 0")
    print("Component thresholds at 1.03 are 5.22 and 4.08.")
    checked = check_small_labels(STRICT, PATH_RATIO)
    check_small_labels(WEAK, PATH_RATIO)
    print(f"{checked:,} mixed cases   minimum slack 0   thresholds at 1.028 are 5.5 and 4.11.")
