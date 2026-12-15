"""Shared exact-integer helpers for the W260-W263 referee checks (both signs)."""


def T(n, s=1):
    """Shortcut map for 3n+s (s=+1 Collatz, s=-1 the 3n-1 map)."""
    return (3*n + s)//2 if n % 2 else n//2


def parents(z, s=1):
    """All positive predecessors of z under T(., s)."""
    out = [2*z]
    w = 2*z - s
    if w % 3 == 0:
        p = w//3
        if p > 0 and p % 2 == 1 and T(p, s) == z:
            out.append(p)
    return out


def path(x, n, s=1):
    v = [x]
    for _ in range(n):
        v.append(T(v[-1], s))
    return v


def first_from_below(z, y, depth, s=1):
    """Least k<=depth such that some positive u<y has T^k u = z (None if none)."""
    layer = {z}
    if z < y:
        return 0
    for k in range(1, depth+1):
        layer = {p for w in layer for p in parents(w, s)}
        if any(p < y for p in layer):
            return k
    return None
