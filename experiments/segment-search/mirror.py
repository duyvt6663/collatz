"""Exact-arithmetic checks of seg.c on scaled-down ranges. No floating point.

mirror(a, s, b): the same tree and the same tests as seg.c, with rational arithmetic and no margins.
endtoend(a, s, b, hi): for every odd n in [X0, hi): walk the tree along n's own parity sequence to the
   leaf, and if all iterates up to the leaf depth are >= X0, check with exact fractions that the odd
   iterates before that depth have reciprocals adding up to at most cnt / Y.
"""
import sys
from fractions import Fraction as F
sys.setrecursionlimit(100000)


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def closed(j, r, cnt, A, rhomax, X0, Y):
    """exact version of seg.c's test: least n = r mod 2^j with n >= X0*rhomax - A/3 has n >= A*Y/cnt"""
    if cnt == 0:
        return False
    lb = X0 * rhomax - A / 3            # every admissible n is >= lb
    mod = 1 << j
    # least n congruent to r, n >= lb
    if r >= lb:
        nstar = r
    else:
        k = -((r - lb) // mod)          # ceil((lb - r)/mod)
        nstar = r + k * mod
    return nstar >= A * Y / cnt


def mirror(a, s, b, maxdepth=400):
    X0, Y = a << s, b << s
    stats = {"nodes": 0, "leaves": 0, "maxdepth": 0, "fail": 0}

    def dfs(j, r, v, pow3, cnt, A, rho, rhomax):
        stats["nodes"] += 1
        if closed(j, r, cnt, A, rhomax, X0, Y):
            stats["leaves"] += 1
            return
        stats["maxdepth"] = max(stats["maxdepth"], j)
        if j >= maxdepth:
            stats["fail"] += 1
            return
        if j == 0:
            dfs(1, 1, 2, 3, 1, F(1), F(2, 3), F(1))
            return
        # odd child
        r1, v1 = (r, v) if v % 2 == 1 else (r + (1 << j), v + pow3)
        nr = rho * F(2, 3)
        dfs(j + 1, r1, (3 * v1 + 1) // 2, pow3 * 3, cnt + 1, A + rho, nr, max(rhomax, nr))
        # even child
        r1, v1 = (r, v) if v % 2 == 0 else (r + (1 << j), v + pow3)
        nr = rho * 2
        dfs(j + 1, r1, v1 // 2, pow3, cnt, A, nr, max(rhomax, nr))

    dfs(0, 0, 0, 1, 0, F(0), F(1), F(1))
    return stats


def endtoend(a, s, b, hi_mult=4, maxdepth=2000):
    X0, Y = a << s, b << s
    tested = admissible = worst_num = 0
    worst = F(0)
    deepest = 0
    for n in range(X0 | 1, hi_mult * X0, 2):
        tested += 1
        # walk the tree along n's own parity sequence, with the mirror test at each depth
        j, cnt, A, rho, rhomax = 0, 0, F(0), F(1), F(1)
        x = n
        orbit = [n]
        while True:
            r = n % (1 << j) if j > 0 else 0
            if closed(j, r, cnt, A, rhomax, X0, Y):
                break
            if j >= maxdepth:
                raise SystemExit(f"no leaf for n={n} within {maxdepth}")
            if x % 2 == 1:
                A += rho
                cnt += 1
                rho = rho * F(2, 3)
            else:
                rho = rho * 2
            rhomax = max(rhomax, rho)
            x = T(x)
            orbit.append(x)
            j += 1
        deepest = max(deepest, j)
        if min(orbit) < X0:
            continue                    # n is not admissible for this leaf: nothing is claimed
        admissible += 1
        odd = [y for y in orbit[:j] if y % 2 == 1]
        assert len(odd) == cnt and cnt >= 1
        total = sum(F(1, y) for y in odd)
        ratio = total * Y / cnt         # must be <= 1
        if ratio > worst:
            worst, worst_num = ratio, n
        if ratio > 1:
            raise SystemExit(f"VIOLATION at n={n}: depth {j}, ratio {float(ratio)}")
    return tested, admissible, float(worst), worst_num, deepest


class _Done(Exception):
    pass


def subtree(a, s, b, splitdepth, index, maxdepth=100000):
    """exact mirror of one subtree of seg.c: the index-th node (in seg.c's order: odd child first)
    among all nodes that reach depth `splitdepth`"""
    X0, Y = a << s, b << s
    st = {"nodes": 0, "leaves": 0, "maxdepth": 0, "fail": 0, "split": 0, "root": None}
    import sys as _s
    _s.setrecursionlimit(1000000)

    def dfs(j, r, v, pow3, cnt, A, rho, rhomax, inside):
        if j == splitdepth:
            me = st["split"]
            st["split"] += 1
            if me != index:
                return
            inside = True
            st["root"] = (j, r)
        if inside:
            st["nodes"] += 1
        if closed(j, r, cnt, A, rhomax, X0, Y):
            if inside:
                st["leaves"] += 1
        else:
            if inside:
                st["maxdepth"] = max(st["maxdepth"], j)
            if j >= maxdepth:
                st["fail"] += 1
            elif j == 0:
                dfs(1, 1, 2, 3, 1, F(1), F(2, 3), F(1), inside)
            else:
                r1, v1 = (r, v) if v % 2 == 1 else (r + (1 << j), v + pow3)
                nr = rho * F(2, 3)
                dfs(j + 1, r1, (3 * v1 + 1) // 2, pow3 * 3, cnt + 1, A + rho, nr, max(rhomax, nr), inside)
                r1, v1 = (r, v) if v % 2 == 0 else (r + (1 << j), v + pow3)
                nr = rho * 2
                dfs(j + 1, r1, v1 // 2, pow3, cnt, A, nr, max(rhomax, nr), inside)
        if j == splitdepth and inside:
            raise _Done()

    try:
        dfs(0, 0, 0, 1, 0, F(0), F(1), F(1), False)
    except _Done:
        pass
    return st


def sample(a, s, b, count, seed, span_num=3, span_den=2, maxdepth=5000):
    """random odd n in [X0, X0*span): walk to the leaf along n's own parity sequence (exact tests) and,
    if every iterate up to the leaf depth is >= X0, check the leaf's inequality with exact fractions"""
    import random
    rnd = random.Random(seed)
    X0, Y = a << s, b << s
    hi = X0 * span_num // span_den
    tested = admissible = 0
    worst, worst_n, deepest, deepest_n = F(0), 0, 0, 0
    for _ in range(count):
        n = rnd.randrange(X0, hi) | 1
        tested += 1
        j, cnt, A, rho, rhomax = 0, 0, F(0), F(1), F(1)
        x = n
        orbit = [n]
        while True:
            r = n % (1 << j) if j > 0 else 0
            if closed(j, r, cnt, A, rhomax, X0, Y):
                break
            if j >= maxdepth:
                raise SystemExit(f"no leaf for n={n}")
            if x % 2 == 1:
                A += rho
                cnt += 1
                rho = rho * F(2, 3)
            else:
                rho = rho * 2
            rhomax = max(rhomax, rho)
            x = T(x)
            orbit.append(x)
            j += 1
        if j > deepest:
            deepest, deepest_n = j, n
        if min(orbit) < X0:
            continue
        admissible += 1
        odd = [y for y in orbit[:j] if y % 2 == 1]
        assert len(odd) == cnt and cnt >= 1
        ratio = sum(F(1, y) for y in odd) * Y / cnt
        if ratio > worst:
            worst, worst_n = ratio, n
        if ratio > 1:
            raise SystemExit(f"VIOLATION at n={n}: depth {j}, ratio {float(ratio)}")
    return tested, admissible, float(worst), worst_n, deepest, deepest_n


if __name__ == "__main__":
    mode = sys.argv[1]
    a, s, b = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if mode == "sample":
        t, adm, w, wn, d, dn = sample(a, s, b, int(sys.argv[5]), int(sys.argv[6]))
        print(f"sample a={a} s={s} b={b}: random odd starts in [X0, 1.5 X0) tested {t}, admissible at their leaf {adm}, "
              f"largest (sum of reciprocals)*Y/cnt = {w:.9f} at n={wn}, deepest leaf {d} at n={dn}")
    elif mode == "subtree":
        d, i = int(sys.argv[5]), int(sys.argv[6])
        st = subtree(a, s, b, d, i)
        print(f"subtree a={a} s={s} b={b} split={d} index={i}: nodes {st['nodes']} leaves {st['leaves']} maxdepth {st['maxdepth']} failures {st['fail']}")
    elif mode == "mirror":
        print("mirror", a, s, b, mirror(a, s, b))
    else:
        t, adm, w, wn, d = endtoend(a, s, b)
        print(f"endtoend a={a} s={s} b={b}: odd starts tested {t}, admissible at their leaf {adm}, "
              f"largest (sum of reciprocals)*Y/cnt = {w:.6f} at n={wn}, deepest leaf {d}")

