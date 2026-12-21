"""Replay carries, merges and deadline weights on actual shortcut orbits."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
from runpy import run_path


defs = run_path(str(Path(__file__).with_name("check_visit_sites.py")))
BASE, step, site, eligible, entry = (defs[k] for k in ("BASE", "step", "site", "eligible", "entry"))


def budget(v):
    return 6500+isqrt(v)


def weights(n):
    b, p, q = 0, 1, []
    for j in range(n+1):
        while 9*p <= 4**j:
            b += 1
            p *= 9
        assert 3**(2*b+j) == p <= 4**j < 9*p
        q.append(comb(n, n//2+b))
        p *= 3
    assert q == sorted(q, reverse=True)
    return q


def cut(v):
    # Use a finite test of the cut conditions. At this size the asymptotic
    # threshold does not force them, so count only the arrows that qualify.
    x, j, f = v, 0, 1
    while x > max(BASE, v//32):
        if x % 2:
            f *= 3
        x = step(x)
        j += 1
        assert j < 4096
    z = x
    assert 0 <= (z << j)-f*v <= j << j
    if j*(1 << j)+f*budget(v) > isqrt(z) << j:
        return None
    low, l, g, score, w, last, prod = 0, 0, 1, 0, z, 0, 1
    while x > BASE:
        score += 10000*(x % 2)-6309
        if x % 2:
            g *= 3
        x = step(x)
        l += 1
        assert l < 4096
        if score <= low:
            low, w, last, prod = score, x, l, g
    s, kpow = j+last, f*prod
    assert 0 <= (w << last)-prod*z <= 6499 << last
    assert w < v and eligible(w)
    assert (w << s)-kpow*v+kpow*budget(v) <= budget(w) << s
    return w, s, kpow


def trial():
    assert F(1, 2*F(".07348964")) < F("6.804")
    for c, r in ((F(".07348964"), F("12.608")), (F(".07479224"), F("12.371"))):
        assert r*c > 1-c
    # A nonzero entry and a transfer to a second site. Test both endpoints
    # of the *original* interval against both of the local integer tests.
    q = weights(256)
    sources, links, core = {}, {}, 0
    for v in range(1 << 23, (1 << 23)+(1 << 18)):
        if eligible(v):
            y = (4*v-1)//3 if v % 3 == 1 else 2*v
            target, r, f = entry(y)
            assert r > 0 and target == v
            sources[v] = y, r, f
    for v in sources:
        c = cut(v)
        if c:
            links[v] = c
    assert links
    columns = defaultdict(F)
    num = inner = outer = 0
    # Charge the discarded launches in full. Sum the kept ones at their
    # receivers, keeping rational error in the incoming columns explicit.
    actual = F(0)
    early = F(0)
    kept = F(0)
    kept_hits = 0
    receiver_cost = {}
    u = 3**9
    for v, (y, r, f) in sources.items():
        if v in links:
            continue
        x, den, z = v, 1 << r, y*f
        for weight in q:
            if x <= 2:
                break
            if 2*u*den <= z < 3*u*den:
                kept += F(weight, v)
                kept_hits += 1
            if x % 2:
                z *= 3
            x, den = step(x), den*2
    for v, (w, s, g) in links.items():
        y, r, f = sources[v]
        a, b = y*f, 1 << r
        assert w*2**(r+s)-a*g <= budget(w)*2**(r+s)
        columns[w] += F(w, v)
        x, scale, cap, cost = v, 1, 0, 0
        for j in range(len(q)):
            if x <= 2:
                break
            correct = 2*u*(b << j) <= a*scale < 3*u*(b << j)
            left = 2*u*(1 << j) <= (v-6499)*scale and v*scale < 3*u*(1 << j)
            right = 2*u*(1 << j) <= v*scale and (v-budget(v))*scale < 3*u*(1 << j)
            assert left <= correct <= right
            num += correct
            inner += left
            outer += right
            if j >= s:
                assert scale % g == 0
                h = scale//g
                if correct:
                    assert 2*u*(1 << (j-s)) <= w*h < 4*u*(1 << (j-s))
                    assert (w-budget(w))*h < 3*u*(1 << (j-s))
                    core += 1
                    cap += q[j-s]
            if correct:
                cost += q[j]
            if x % 2:
                scale *= 3
            x = step(x)
        assert cost <= s*q[0]+cap
        actual += F(cost, v)
        early += F(s*q[0], v)
        if w not in receiver_cost:
            y, den, f, total = w, 1, 1, 0
            for weight in q:
                if y <= 2:
                    break
                if 2*u*den <= w*f and (w-budget(w))*f < 3*u*den:
                    total += weight
                if y % 2:
                    f *= 3
                y, den = step(y), den*2
            receiver_cost[w] = total
        assert cap <= receiver_cost[w]
    moved = sum((F(c, w)*columns[w] for w, c in receiver_cost.items()), F(0))
    receiver_max = max(columns.values())
    assert receiver_max < F(37, 1000)
    assert actual + kept <= early + kept + moved
    assert moved <= receiver_max*sum((F(c, w) for w, c in receiver_cost.items()), F(0))
    print("Exceptions and their selected visits", len(sources)-len(links), kept_hits)
    print("Tested launches, fitting cuts, distinct receivers", len(sources), len(links), len(columns))
    print("Inner, actual, adjusted, actual after cut", inner, num, outer, core)
    print("Largest incoming weight, rounded up in thousandths", max(-(-1000*t.numerator//t.denominator) for t in columns.values()))
    assert core > 0 and len(columns) < len(links)
    assert inner <= num <= outer


if __name__ == "__main__":
    trial()
