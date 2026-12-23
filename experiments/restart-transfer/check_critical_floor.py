"""Check the critical floor constants and individual cuts using integer arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def log_bounds(x, n=30):
    z = (x-1)/(x+1)
    v = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    rem = 2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
    return v-rem, v+rem


def entropy(x):
    low, high = log_bounds(F(2))
    a, b = log_bounds(x)
    c, d = log_bounds(1-x)
    return (-b*x-d*(1-x))/high, (-a*x-c*(1-x))/low


def constants():
    l2, u2 = log_bounds(F(2))
    l3, u3 = log_bounds(F(3))
    l, u = F('.63092975357'), F('.63092975358')
    assert l < l2/u3 < u2/l3 < u
    t, q = F('.6309'), F('.63091')
    assert t < q < l
    assert 1-q*u3/l2 > F('.00003')
    assert 400000 > 10+10/(1-q*u3/l2)
    # 2^B - 1 >= B ln 2
    assert 3*10000*(l2/q-u3) > 1
    assert 3*65536*(l2/t-u3) > 2
    assert (3*65536+1)**6309 < 65536**6309 << 10000
    t0, t1 = entropy(t)
    q0, q1 = entropy(q)
    p0, p1 = entropy(u)[0], entropy(l)[1]
    h, p = F('.949978541'), F('.949955527')
    assert h < t0 < t1 < h+F('1e-9')
    assert p < p0 < p1 < p+F('1e-9')
    assert p1 < q0 <= q1 < t0
    assert 2*(1-t1) > F('.07348964') > 1-p0 > 1-t0
    assert F('.07348964')+p0-1 > F('.0234')
    assert 1-p0 < F('.050045')
    assert 1-t1 > F('.050021')
    print('critical, intermediate, site entropies', *(float(x) for x in (p0,q0,t0)))


def rotations():
    tested = 0
    for a, b in ((6309,10000), (63091,100000), (3,5), (5,8)):
        for n in range(1, 11):
            for bits in product((0,1), repeat=n):
                steps = tuple(b*x-a for x in bits)
                d = sum(steps)
                good = []
                for i in range(n):
                    y = 0
                    for step in steps[i:]+steps[:i]:
                        y += step
                        if y <= 0:
                            break
                    else:
                        good.append(i)
                assert len(good) <= max(0, d)
                if good:
                    heights = [sum(steps[good[0]:j]) for j in good]
                    assert heights == sorted(set(heights)) and heights[-1] < d
                tested += 1
    return tested


def cut(z, a, e, cap, length, stats):
    xs, ks = [z], [0]
    scores = [0]
    for i in range(1,length+1):
        y = xs[-1]
        bit = y % 2
        xs.append((3**bit*y + bit)//2)
        ks.append(ks[-1]+bit)
        scores.append(e*ks[-1]-a*i)
    l = max(i for i, v in enumerate(scores) if v == min(scores))
    w, k = xs[l], ks[l]
    assert all(e*(ks[i]-k) > a*(i-l) for i in range(l+1, length+1))
    assert e*k <= a*l
    for i in range(l+1):
        j, count = l-i, k-ks[i]
        assert e*count <= a*j
        # Affine error in outgoing coordinates and the strict suffix comparison.
        error = (w << j) - 3**count*xs[i]
        assert 0 <= error <= cap*((1 << j)-3**count)
        if i < l and w > cap:
            assert xs[i] > w
    if w > 2*cap:
        b, c = z.bit_length()-1, w.bit_length()-1
        assert c <= b and (w << l) <= 2*z*3**k
        assert 3**k << b <= 1 << (l+c+1)
        assert 1 << (l+c) <= 3**k << (b+2)
        assert (w-cap) << l <= z*3**k <= w << l
        stats['large cuts'] += 1
        stats['positive large cuts'] += l > 0
    if l < length:
        stats['strict tails'] += 1
    stats['cuts'] += 1


def cases():
    counts = Counter()
    # Include shortened horizons so a nonzero fraction of cuts stay high.
    for a, e, cap in [(11,20,3), (5,8,33), (63091,100000,10000)]:
        l2 = log_bounds(F(2))[0]
        u3 = log_bounds(F(3))[1]
        assert 3*cap*(l2*e/a-u3) > 1
        for b in range(3, 18):
            for z in range(1 << b, 2 << b, max(1, (1 << b)//512)):
                cut(z,a,e,cap,b,counts)
                cut(z+1,a,e,cap,2*b+1,counts)
    assert counts['positive large cuts'] and counts['strict tails']
    # Budget left for n full rounds at the lower exponent.
    d0 = 400000
    for b in range(1, 1000):
        L, H = d0*(b+1), 4*d0
        assert L >= b + F(b+2,1)/F('.00003')
        for n in (0,1,10,10000):
            for j in (1,2*b,3*L):
                assert (1+(n+1)*H)*(1+b)-j-L >= (1+n*H)*(1+b)
    return counts


if __name__ == "__main__":
    constants()
    print('rotation tests', rotations())
    print(dict(cases()))
