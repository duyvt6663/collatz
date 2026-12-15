"""Reconstruct the Farey interval and compare both events with integer arithmetic."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def exception_bound(horizon):
    # Stern-Brocot descent using only powers. Keep the lower and upper endpoints.
    p, q, r, s = 0, 1, 1, 1
    while q + s <= horizon:
        a, b = p+r, q+s
        if 3**a < 1 << b:
            p, q = a, b
        else:
            r, s = a, b
    assert q*r-p*s == 1 and 3**p < 1 << q and 3**r > 1 << s
    # log(A/B) = 2 atanh(z), z=(A-B)/(A+B). Use z < atanh(z) < z/(1-z^2).
    A, B = 1 << q, 3**p
    u, v = A-B, A+B
    lo = p*(v*v-u*u)//(6*u*v)
    hi = p*v//(6*u)
    assert lo == hi
    print("Farey", p, q, r, s, "next denominator", q+s, "bound", hi)
    return hi


def short_bound(n):
    # Enumerate every possible r, including non-realizable pairs.
    return max((r*(1 << j)//(3*((1 << j)-3**r)), j, r)
               for j in range(1, n+1) for r in range(j+1) if 3**r < 1 << j)


def events(x, sign, n):
    y, power = x, 1
    pure = descent = None
    for j in range(1, n+1):
        if y % 2:
            y = (3*y+sign)//2
            power *= 3
        else:
            y //= 2
        if pure is None and power < 1 << j:
            pure = j
        if descent is None and y < x:
            descent = j
        if pure and descent:
            break
    return pure, descent


def controls(bound):
    for sign in (1, -1):
        hist = Counter()
        unmatched, missing = [], []
        for x in range(2, bound+1):
            p, d = events(x, sign, 480)
            if p != d:
                unmatched.append((x, p, d))
            elif p is None:
                missing.append(x)
            else:
                hist[p] += 1
        print(sign, "matched finite", sum(hist.values()), "max", max(hist),
              "ties", hist[max(hist)], "mismatches", len(unmatched), unmatched[:5],
              "neither", missing)
        if sign == 1:
            assert not unmatched and not missing
    assert events(1, 1, 480) == (2, None)
    for x in (1, 5, 17):
        y, r, j = x, 0, 0
        while True:
            r += y % 2
            j += 1
            y = (3*y-1)//2 if y % 2 else y//2
            assert y >= x and 3**r > 1 << j and j <= 480
            if y == x:
                break
        print("minus minimum", x, "period", j, "multiplier", 3**r, "/", 1 << j)


if __name__ == "__main__":
    assert exception_bound(301993) == 7216102492
    for n in (250, 468, 480):
        b, j, r = short_bound(n)
        print("through", n, "short bound", b, "at", j, r)
    assert b == 27155
    controls(b)
