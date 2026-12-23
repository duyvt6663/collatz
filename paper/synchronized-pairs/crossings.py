"""Exact checks for early crossings and the number of supplying labels.

Run with python3 -I -B crossings.py. The path floor is a hypothesis.
All inequalities below are checked before any conversion to float.
"""
from fractions import Fraction as F
from math import isqrt


RHO = F(257, 250)
# a, tau, extra cost per passing label, last level, cost ceiling
COMPONENT = (
    (F(0), F(88, 81), 25, 2, F('4.427943')),
    (F(3, 10), F(23, 20), 64, 3, F('4.460335')),
)


def sqrt_up(x):
    scale = 10**16
    return F(1 + isqrt(x.numerator * scale**2 // x.denominator), scale)


def affine_control(orbit):
    """Check the actual integer affine relation on the supplied control."""
    values = list(orbit.values)
    if orbit.cycle:
        values.append(values[0])
    power, shift, scale = 1, 0, 1
    for i, bit in enumerate(orbit.parity):
        x, y = values[i:i+2]
        if not isinstance(x, int) or not isinstance(y, int):
            return False
        if min(x, y) < 1 or x % 2 != bit:
            return False
        if bit:
            power *= 3
            shift = 3*shift + scale
        scale *= 2
        if scale*y - shift != power*values[0]:
            return False
    return True


def schedule(b):
    """The reciprocal weights sum to one over positive odd counts."""
    if b < 1:
        raise ValueError("start with an odd parent")
    k = b.bit_length() - 1
    return 2**k * (k+1) * (k+2)


def floor_log2(x):
    """Exact for rational x >= 1."""
    assert x >= 1
    d = x.numerator.bit_length() - x.denominator.bit_length()
    return d - (x < 2**d)


def keep(word, threshold):
    """Test one parity word in departure order. No survival data are used."""
    if threshold < 2 or not word:
        raise ValueError("use a positive length and threshold at least two")
    prefix = [F(1)]
    correction = at_max = F(0)
    i = 0
    for j, bit in enumerate(word, 1):
        if bit:
            correction += prefix[-1]/3
        prefix.append(prefix[-1]*2/(3 if bit else 1))
        if prefix[j] > prefix[i]:
            i, at_max = j, correction
    g = (1 + min(i, len(word)-i)).bit_length() - 1
    cutoff = threshold + g + 4*g.bit_length()
    d = floor_log2(prefix[i])
    if d < cutoff:
        return True
    heights = [F(1, 2**(floor_log2(prefix[i]/x)//8)) for x in prefix[i:]]
    base = 1 + sum(heights[:-1])
    theta = heights[-1] / (base * (base + heights[-1]))
    return 4 * 2**((d-cutoff)//4) * theta < (1 + at_max/2**d)**2


def check_constants():
    # The square of the optimized crossing constant is (1+z+z^2)/(1-z)^2.
    z = sqrt_up(F(1, 3))
    assert (1+z+z*z)/(1-z)**2 < F('3.271')**2
    # The grouped suffix charge has constant < 23.
    v = sqrt_up(F(1, 2))
    assert 2*F(4, 3)**5 * (3*(1 + v + v*v + v**3))**2 < 23**2
    assert 3**63 < 2**100 and 3**631 > 2**1000
    assert 63**4 > 3*37**4 and 631**2 < 3*369**2
    # Compare the two estimates through X on both orientations, E_n = 0.
    n, q, w, x = 64, 2**28, 2**30, 2**71
    ratio, time = F(x+w, x), F(n, 4*w-1)
    loss = 2*w*ratio*sqrt_up(ratio)*(F(n, q*isqrt(q))
                                   + F('3.271')*time*sqrt_up(time))
    old_lower = F(2*sum(1+i*q for i in range(1, n+1)), q*isqrt(q))
    assert loss < F('.0441') and old_lower > F('.2539')
    return loss


def log_interval(x):
    """Bound the natural logarithm of x in [1, 3] by its positive series."""
    assert 1 <= x <= 3
    w = F(x-1, x+1)
    lower = sum(2*w**j/j for j in range(1, 80, 2))
    return lower, lower+2*w**81/(81*(1-w*w))


def check_exponents():
    # Bracket log_3(2), then use decreasing binary entropy above one half.
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    low, high = F('.6309297535714'), F('.6309297535715')
    assert low < lo2/hi3 < hi2/lo3 < high
    sigma0, sigma1 = F('.9499555271882'), F('.9499555271885')
    for p, direction in ((low, 1), (high, 0)):
        entropy = (p*log_interval(1/p)[direction]
                   + (1-p)*log_interval(1/(1-p))[direction])
        if direction:
            assert entropy/lo2 < sigma1
        else:
            assert entropy/hi2 > sigma0
    assert F('2.590578') < 3*sigma0/(3-2*sigma0)
    assert 3*sigma1/(3-2*sigma1) < F('2.590579')
    a0 = sigma0*(1-sigma1)/(3-sigma0)
    a1 = sigma1*(1-sigma0)/(3-sigma1)
    b0 = F(3, 2)+3*sigma0/(3-sigma0)
    b1 = F(3, 2)+3*sigma1/(3-sigma1)
    assert F('.9238391036') < sigma0-a1*(3-2*sigma0)/(1-a1)
    assert sigma1-a0*(3-2*sigma1)/(1-a0) < F('.9238391037')
    assert F('2.9943720366') < (b0+3*a0/2)/(1-a0)
    assert (b1+3*a1/2)/(1-a1) < F('2.9943720367')
    assert F(46, 128) < F(1, 2) and 4*F(23, 128)**2 < 1


def check_delays():
    assert F('1.04')*(2-F(1, 393216)) > F('2.07999')
    for ratio, bound in [('1.04', '.1176'), ('2.07999', '2.19')]:
        w = (F(ratio)-1)/(F(ratio)+1)
        assert 6*(w+w**3/3) > F(bound)
    tau = F(5, 2)
    price = tau*tau/8 + tau**4/64
    assert price == F(1425, 1024)
    limit = 2*(F(39, 4)*F('.001838'))**2/price
    assert limit == F(856384854, 1855468750000) > F('.00046154')
    return limit


def quota_rows():
    """Count the surviving supplying labels and then their selected weight."""
    tau, c = F(55, 47), F(2, 5)
    assert tau*(c+9) == 11 and 5*c == 2
    floor = F(16, 33)
    assert 1-F(17, 33) == floor <= 2-F(34, 33)
    assert (F('.0022')-F('.00055'))**2/F('.0022') == F('.0012375')
    for last, mean, level, cap, count, weight in [
            (2, '2', 8, '4.793343', '.00066', '.000155'),
            (4, '2.05', 16, '4.780023', '.000021', '.0000049')]:
        cost = (9+c)*(tau/8)**(last+1)
        for i in range(last+1):
            v = F(3, 2) + F(2**i, 2**21)
            z = max(v+F(128*2**i, 2**20), (RHO if i else F(501, 500))*v)
            price = (sqrt_up(z**3)+F(1, 32768))**2 + 4*v**3/64 + c*RHO**3
            cost += (tau/8)**i * price
        assert cost < F(cap)
        budget = (c+9/F(mean)-F(cap))/22
        exceptions = sum((tau/8)**i for i in range(last+1))*(RHO/level)**3
        kept = (budget-exceptions)/sum(tau**i for i in range(last+1))
        assert kept > F(count)
        assert F(count)*floor**2 > F(weight)
        yield mean, level, kept, kept*floor**2


def common_cost():
    a, b, even = F(4, 5), F(41, 5), F(53, 5)
    assert b*b / (4*(even/(1+even)-a)) == F(48749, 330) < 148
    v = F(3, 2) + F(1, 2**21)
    z = v + F(64, 2**20)
    w = F(1, 11585) + F(512, 262143)
    cost = even/8 + z**3 + v**3*(F(5, 64) + 8*w*w)
    assert cost < F('4.9642')
    return cost


def component_cost(row):
    a, tau, debit, last, ceiling = COMPONENT[row]
    outer, b = a + F(1, 8), 10-a
    assert tau*(outer+b) >= 11+2*a
    diff = tau*outer - a/(1-a)
    assert diff > 0
    extra = b*b/(4*(1-a)) + (b*max(0, 1/(1-a)-tau))**2/(4*diff)
    assert extra == (F(25), F(2154661, 33700))[row] <= debit
    cost = (outer+b)*(tau/8)**(last+1)
    for i in range(last+1):
        v = F(3, 2) + F(2**i, 2**21)
        z = max(v + F(128*2**i, 2**20), (RHO if i else 1)*v)
        price = (sqrt_up(z**3) + F(1, 32768))**2 + 5*v**3/64 + RHO**3/8
        cost += (tau/8)**i * price
    assert cost < ceiling
    return cost


def rows():
    """Population, M ceiling, K ceiling, L, bound before and after exclusions."""
    common_cost()
    for mean, inner, level, bound in [('1.95', '1', 20, '.00014'),
                                      ('2', '.8', 12, '.00028')]:
        initial = (F('.8') + F('8.2')/F(mean) + 1-F(inner)-F('4.9642'))/148
        final = initial - (RHO/level)**3
        assert final > F(bound)
        yield 'common', mean, inner, level, initial, final
    for index, mean, level, bound in [(0, '2', 4, '.0022'),
                                      (0, '2.25', 8, '.00091'),
                                      (1, '2.4', 27, '.000006')]:
        component_cost(index)
        a, tau, debit, last, cap = COMPONENT[index]
        total = sum(tau**i for i in range(last+1))
        weighted = sum((tau/8)**i for i in range(last+1))
        budget = a+F(1, 8)+(10-a)/F(mean)-cap
        initial = budget/((debit+1)*total)
        final = initial - (RHO/level)**3 * weighted/total
        assert final > F(bound)
        yield 'component', mean, '-', level, initial, final


if __name__ == '__main__':
    check_exponents()
    print('Delayed weight threshold when the passing mass is zero', check_delays())
    print('Both orientations at 64 steps, rounded upper estimate', float(check_constants()))
    print('Population M K L supplying/C before and after (rounded)')
    for pop, m, k, level, before, after in rows():
        print(pop, m, k, level, float(before), float(after))
    print('M L supplying/C and selected quota square/C (rounded)')
    for m, level, count, weight in quota_rows():
        print(m, level, float(count), float(weight))
