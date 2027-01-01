"""Exact numerical enclosures and small finite replays for Binary.md."""

from fractions import Fraction as Q
from itertools import accumulate, product
from pathlib import Path
from runpy import run_path


def bounds():
    lib = run_path(str(Path(__file__).with_name("constants.py")))
    D, ratio = lib["distinct"], lib["ratio"]
    B = tuple(lib[k] for k in "abzc")
    L, R = lib["d"] - Q(".000101"), lib["d"] - Q(".000100337")
    w, A = R-L, D(*B, lib["d"])
    assert 1/(4*w) > 377073 and 1/(4*(L-2)) < Q(".75")
    assert 4*lib["mh"]**3 < 9*lib["pl"]*Q(".036")**2
    assert lib["mh"] < Q(1, 4)
    left, right = D(*B, L), D(*B, R)
    lo, hi = ratio(left, A)[0], ratio(right, A)[1]
    assert Q(".999597") < lo < hi < Q(".999601")
    extra = Q(".036")*w**3*ratio(D(*B[:3]), A)[1]
    six = ratio(D(*B, L, R), A)[1]
    gap = ratio(right, A)[0]-ratio(left, A)[1], hi-lo
    beta = gap[0]/hi, (gap[1]+six+extra)/lo
    mean = gap[0]/(4*w*hi), gap[1]/(4*w*lo)
    # Only one coordinate varies. Each second derivative is at most 1000.
    step = Q("1e-20")
    s_r = ((right[0]-D(*B, R-step)[1])/step-500*step)/A[1]
    s_l = ((D(*B, L+step)[1]-left[0])/step+500*step)/A[0]
    six_d = (D(*B, R, R+step)[1]/step+500*step)/A[0]
    assert s_r*lo/hi > Q("3.98")
    assert s_l*hi/lo < Q("3.98006") and six_d < Q(".00602")
    s1, s2 = Q("3.98"), Q("3.9861")
    mass = w*(s1-s2/2)/hi, w*(s2-s1/2)/lo
    tail = (s1-s2/2)/(16*w*hi), (s2-s1/2)/(16*w*lo)
    assert Q("1.317e-6") < mass[0] <= mass[1] < Q("1.325e-6")
    assert 187380 < tail[0] <= tail[1] < 188250
    threshold = 1_500_000
    h = 1/(4*w*threshold)
    assert 0 < h < 1
    cost = s1*h/(4*hi), s2*h/(4*lo)
    assert Q(".2502") < cost[0] < cost[1] < Q(".2507")
    assert s2/(4*lo)-cost[0] < Q(".747")
    assert tail[1]/threshold**2 < Q(".084e-6")
    print("Rational enclosures. Decimal displays only")
    for label, (a, b) in [("kept above .75, ppm", mass),
                          ("moving limit, ppm", beta),
                          ("scaled mean", mean),
                          ("tail coefficient", tail),
                          ("uniform slopes", (s_r*lo/hi, s_l*hi/lo+six_d)),
                          ("tail contribution", cost)]:
        scale = 10**6 if "ppm" in label else 1
        print(label, float(a*scale), float(b*scale))
    assert Q("1.98e-6") < 4*w*Q(".75") == Q("1.989e-6")
    assert Q(".995402") < mean[0] <= mean[1] < Q(".995405")
    assert Q("2.6398e-6") < beta[0] <= beta[1] < Q("2.6439e-6")


def step(v):
    return (3*v+1)//2 if v % 2 else v//2


def hit(v, deadline):
    for _ in range(deadline):
        if v == 1:
            return 1
        v = step(v)
    return int(v == 1)


def prefixes():
    # The deadlines and lengths here are deliberately small.
    selected = 0
    total = even = local_bias = Q(0)
    left, right = 2, 7
    by_length = [Q(0)]*(right+1)
    word_hits = [Q(0)]*(left+2)
    for x in range(512, 1024):
        if [hit(x >> (10-j), 27+j) for j in (4, 6, 8, 10)] != [1, 0, 1, 0]:
            continue
        selected += 1
        q = []
        evens = Q(0)
        for j in range(right+1):
            v0 = x << j
            row = [hit(v0+k, 37+j) for k in range(1 << j)]
            q.append(Q(sum(row), len(row)))
            by_length[j] += q[-1]
            if j:
                assert 2*Q(sum(row[::2]), len(row)) == q[-2]
            if left < j:
                evens += Q(sum(row[::2]), len(row))
                for t in range(left+2):
                    word_hits[t] += Q(sum(row[::1 << t]), len(row))
        mass = sum(q[left+1:])
        total += mass
        even += evens
        if mass:
            delta = Q(1, 2)-evens/mass
            assert 2*delta*mass == q[right]-q[left]
            local_bias += delta*mass
        else:
            assert q[left] == q[right] == 0
    assert selected > 0 and 0 < even < total
    assert 2*local_bias == total-2*even == by_length[right]-by_length[left]
    assert by_length[0] == 0 and word_hits[-2] > 0
    for t, v in enumerate(word_hits):
        assert (1 << t)*v == sum(by_length[left+1-t:right+1-t])
    assert Q(1, 2)-word_hits[-1]/word_hits[-2] == (
        by_length[right-left]/(2*sum(by_length[1:right-left+1])))
    print(selected, "fourth prefixes. Exact even probability", even/total)


def words():
    for s in range(1, 12):
        seen = set()
        for u in range(1 << s):
            code = 0
            v, y, z = u, u-(1 << s), u+(257 << s)
            for _ in range(s):
                assert (v & 1) == (z & 1) == (y & 1)
                code = 2*code+(v & 1)
                v, y, z = step(v), step(y), step(z)
            scale = 3**code.bit_count()
            assert 0 <= v < scale and y == v-scale and z == 257*scale+v
            seen.add(code)
        assert len(seen) == 1 << s
    print("All 4094 nonempty parity words through length 11")


def moving():
    cases = 0
    for p0, *ps in product([Q(i, 3) for i in range(4)], repeat=5):
        sums = list(accumulate(ps))
        fuzz = sum(p*(1-p) for p in ps)
        ds = [max(p-p0, Q(0)) for p in ps]
        # Integrate B_x dx/x between its consecutive breakpoints.
        events = sorted((s/d, s) for d, s in zip(ds, sums) if d > 0)
        area = active = prev = Q(0)
        for point, size in events:
            if active:
                area += active*(1/prev**2-1/point**2)
            active += size
            prev = point
        if active:
            area += active/prev**2
        assert area == sum(d*d/s for d, s in zip(ds, sums) if s)
        for x in (Q(2, 3), Q(7, 4), Q(3), Q(31)):
            b = 2*sum(s for d, s in zip(ds, sums) if x*d > s)/x**2
            assert b <= min(2*(1-p0), 2*sums[-1]/x, 1+(1+2*fuzz)/x)
            for eps in (Q(1, 20), Q(1, 4)):
                cut = max(x*(1-p0-eps)-1, 0)
                assert (min(cut, sums[-1])/x)**2 <= b+2*fuzz/(eps*x)
                rhs = b+p0*(1-p0)+2*(eps+1/x)+2*fuzz/(eps*x)
                for k in range(1, len(ps)+1):
                    drift = sum(abs(ps[-1]-p) for p in ps[-k:])
                    assert ps[-1]-p0 <= rhs+(x+drift)/k
                    cases += 1
    print(cases, "moving endpoint bounds and 1024 tail integrals")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    bounds()
    words()
    prefixes()
    moving()
