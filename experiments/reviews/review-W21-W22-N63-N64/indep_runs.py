"""Independent enumerator for W21 section 4 / N64 (written from the statement, not from octave.py or midpoint.py).

A run of n consecutive odd values x_0..x_{n-1} of the odd-to-odd map x -> (3x+sign)/2^{v_2(3x+sign)} is admissible when
    min x_i >= low,  max x_i < 2*cap,  x_i < 2*x_j for all i, j.
Represent x_k = (3^k x_0 + C_k) / 2^{S_k}.  Pruning uses the full condition on the prefix (a prefix of an admissible run is admissible, so this is
necessary); a first attempt pruning only against x_0 exploded in memory and was abandoned.  Every counted class is then spot-checked by direct simulation:
first and last admissible start pass, the neighbours just outside fail.
"""
import sys, time

def odd_step(x, sign):
    y = 3*x + sign
    a = 0
    while y % 2 == 0:
        y //= 2; a += 1
    return y, a

def ceil_div(a, b):
    return -((-a)//b)

def interval(forms, low, cap, full):
    """Integer x0 interval [L,H] satisfying the linear constraints for the forms (A,C,S): x=(A x0 + C)/2^S."""
    L, H = low, 2*cap - 1
    def lt(a, z):   # a*x0 < z
        nonlocal L, H
        if a > 0: H = min(H, ceil_div(z, a) - 1)
        elif a < 0: L = max(L, z//a + 1)
        elif z <= 0: H = L - 1
    for (A, C, S) in forms:
        # low*2^S <= A x0 + C   ->  -A x0 <= C - low*2^S  -> -A x0 < C - low 2^S + 1
        lt(-A, C - low*2**S + 1)
        lt(A, 2*cap*2**S - C)
    pairs = [(i, j) for i in range(len(forms)) for j in range(len(forms)) if i != j] if full else \
            [(0, k) for k in range(1, len(forms))] + [(k, 0) for k in range(1, len(forms))]
    for i, j in pairs:
        A1, C1, S1 = forms[i]; A2, C2, S2 = forms[j]
        # x_i < 2 x_j :  (A1 x0 + C1) 2^S2 < 2 (A2 x0 + C2) 2^S1
        lt(A1*2**S2 - 2*A2*2**S1, 2*C2*2**S1 - C1*2**S2)
    return L, H

def residue(form):
    A, C, S = form
    m = 2**(S+1)
    # (A x0 + C) / 2^S odd integer  <=>  A x0 + C == 2^S (mod 2^{S+1})
    return ((2**S - C) * pow(A, -1, m)) % m, m

def first_in(L, H, r, m):
    f = L + (r - L) % m
    return f if f <= H else None

def is_run(x0, n, low, cap, sign):
    xs = [x0]
    for _ in range(n-1):
        xs.append(odd_step(xs[-1], sign)[0])
    return x0 % 2 == 1 and min(xs) >= low and max(xs) < 2*cap and max(xs) < 2*min(xs), xs

def enumerate_runs(low, cap, sign, want=None, check=True, maxdepth=200):
    """Returns counts[k] = number of admissible starts of k-runs, and (if want) the classes for k == want."""
    states = [[(1, 0, 0)]]
    counts = {}
    classes = []
    k = 1
    while states and k <= maxdepth:
        total = 0
        nxt = []
        for forms in states:
            r, m = residue(forms[-1])
            L, H = interval(forms, low, cap, True)
            f = first_in(L, H, r, m) if L <= H else None
            if f is not None:
                cnt = 1 + (H - f)//m
                total += cnt
                last = f + (cnt-1)*m
                if check:
                    ok1, _ = is_run(f, k, low, cap, sign); ok2, _ = is_run(last, k, low, cap, sign)
                    assert ok1 and ok2, ("unsound", k, f, last)
                    for out in (f - m, last + m):
                        if out > 0:
                            assert not is_run(out, k, low, cap, sign)[0], ("incomplete", k, out)
                if k == want:
                    classes.append((forms[-1], f, cnt, m))
            # extend using weak (necessary) pruning only
            A, C, S = forms[-1]
            for a in (1, 2):   # a >= 3 gives x_{k+1} < x_k / 2, impossible in an admissible run
                nf = forms + [(3*A, 3*C + sign*2**S, S + a)]
                r2, m2 = residue(nf[-1])
                L2, H2 = interval(nf, low, cap, True)
                if L2 <= H2 and first_in(L2, H2, r2, m2) is not None:
                    nxt.append(nf)
        counts[k] = total
        states = nxt
        k += 1
    if states:
        raise RuntimeError("search did not terminate by depth %d" % maxdepth)
    return counts, classes

def descent(classes, low, sign, guard=4096):
    total = worst = 0
    stuck = []
    for (A, C, S), f, cnt, m in classes:
        for i in range(cnt):
            x0 = f + i*m
            y, rem = divmod(A*x0 + C, 2**S)
            assert rem == 0 and y % 2 == 1
            total += 1
            k = 0
            while y >= low:
                y = odd_step(y, sign)[0]
                k += 1
                if k > guard:
                    stuck.append(x0); break
            else:
                worst = max(worst, k)
    return total, worst, stuck

if __name__ == '__main__':
    V = 2**60; low = 2075*V
    t0 = time.time()
    for sign in (1, -1):
        for cap in (2075, 3781, 44247):
            counts, _ = enumerate_runs(low, cap*V, sign)
            mx = max(k for k, c in counts.items() if c > 0)
            print("sign %+d cap %d: longest run %d; counts at 35, 38: %s %s; count at longest %d" %
                  (sign, cap, mx, counts.get(35, 0), counts.get(38, 0), counts[mx]), flush=True)
    for n, cap in ((35, 3781), (38, 44247)):
        counts, classes = enumerate_runs(low, cap*V, 1, want=n)
        tot, worst, stuck = descent(classes, low, 1)
        print("plus n=%d cap=%d: classes %d, starts %d, worst descent %d, stuck %d" % (n, cap, len(classes), tot, worst, len(stuck)), flush=True)
    print("time %.1fs" % (time.time() - t0))
