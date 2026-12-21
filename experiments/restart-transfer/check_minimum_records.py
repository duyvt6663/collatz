"""Exercise first and second cuts, including cases with an earlier minimum."""
from collections import Counter
from fractions import Fraction as F


def trajectory(y, n):
    xs, ks = [y], [0]
    for _ in range(n):
        bit = xs[-1] % 2
        xs.append((3**bit*xs[-1]+bit)//2)
        ks.append(ks[-1]+bit)
    return xs, ks


def record(xs, ks, start, end):
    v = min(xs[start:end+1])
    t = xs.index(v, start, end+1)
    return v, t-start, ks[t]-ks[start]


def recut(xs, ks, j, length, num, den):
    score = lambda i: (den*ks[i]-num*i, -i)
    l = min(range(j, j+length+1), key=score)
    assert all(den*(ks[i]-ks[l]) > num*(i-l) for i in range(l+1, j+length+1))
    assert all(den*(ks[l]-ks[i]) <= num*(l-i) for i in range(j,l+1))
    return l


def experiments():
    stats, grouped, earlier = Counter(), {}, {}
    for b in range(4, 16):
        for v in range(1 << b, 2 << b):
            # A reduced eligible set and additional unfiltered trajectories.
            if not v % 2 and v % 160:
                continue
            xs, ks = trajectory(v, 5*b)
            eligible = all(10000*ks[i] > 6309*i for i in range(1,b+1))
            if not eligible and v % 13 and v % 160:
                continue
            stats['starts'] += 1
            stats['eligible'] += eligible
            if len(set(xs)) != len(xs):
                stats['repeat paths'] += 1
            power = [3**k for k in ks]
            # Lowered barriers. Check the actual inequality on the rounding offset.
            R, C = int(v % 3 == 0), 1
            breach = next((i for i in range(1,2*b+1)
                           if 1 << i > ((1+i)**C * power[i] << R)), None)
            if breach is not None:
                j = breach
                stats['first breach'] += 1
                f = (xs[j] << j)-v*power[j]
                assert 0 <= 3*f <= j << j
                if (v*power[j]+f)*j**C < v*power[j]*(1+j)**C:
                    stats['first strict'] += 1
                    assert all(xs[i] > xs[j] for i in range(j))
            else:
                j = max(range(2*b+1), key=lambda i:
                        F(1 << i, power[i]*(1+abs(b-i))**(2*C)))
                stats['second cut'] += 1
                assert all(1 << i <= ((1+i)**C * power[i] << R)
                           for i in range(2*b+1))

            # l is the absolute recut date here, not its duration.
            for j0 in sorted({0, j, b, 2*b}):
                l = recut(xs,ks,j0,b,11,20)
                w = xs[l]
                if w > 6:
                    assert all(xs[i] > w for i in range(j0,l))
                    m = ks[l]-ks[j0]
                    assert (w-3) << (l-j0) <= xs[j0]*3**m <= w << (l-j0)
                for end in (3*b,5*b):
                    x, d, k = record(xs,ks,0,end)
                    y, f, g = record(xs,ks,l,end)
                    if w <= 6:
                        stats['small cut records'] += 1
                        ys, os = trajectory(w, 64)
                        _, delay, _ = record(ys,os,0,64)
                        assert 1 in ys and d <= l+delay
                        continue
                    if d >= j0:
                        assert d >= l
                        assert (x,d,k) == (y,l+f,ks[l]+g)
                        key = (b,end,j0,ks[j0],l,ks[l],y,f,g)
                        assert grouped.setdefault(key, (x,d,k)) == (x,d,k)
                        stats['full records'] += 1
                        stats['whole eligible'] += eligible
                    else:
                        assert y >= x and x*(1 << d) >= v*power[d]
                        assert (y,l+f,ks[l]+g) != (x,d,k)
                        stats['would lose first date'] += 1
                        stats['would lose value'] += y != x
                        earlier.setdefault('value' if x != y else 'date',
                                           (v, j0, l, end, (x,d,k), (y,l+f,ks[l]+g)))
    assert stats['eligible'] and stats['first strict'] and stats['second cut']
    assert stats['whole eligible'] and stats['repeat paths']
    assert stats['would lose value'] and stats['small cut records']
    print(dict(stats))
    print('distinct regrouping keys', len(grouped), 'earlier minima', earlier)


def long_cut():
    # Scaled example of the long-cut argument with q=3/5, L=3, lambda=1/6.
    assert 3**200 > 2**316 and (1-F(3,5)*F(316,200))*3 < F(1,6)
    high = total = 0
    for b in range(3, 15):
        for v in range(1 << b, 2 << b, max(1,(1 << b)//512)):
            horizon = 4*(b+1)
            xs, ks = trajectory(v, horizon)
            l = recut(xs, ks, 0, horizon, 3, 5)
            w = xs[l]
            a = w.bit_length()-1
            total += 1
            # Shorter than the asymptotic horizon. Use the available tail only.
            if w > 12 and horizon-l >= 3*a:
                assert all(x > w for x in xs[:l])
                assert all((1 << (6*i)) <= (3**(6*(ks[l+i]-ks[l])) << a)
                           for i in range(3*a+1))
                high += 1
    assert high
    print('long cut implication at scaled parameters', high, 'of', total)


if __name__ == "__main__":
    experiments()
    long_cut()
