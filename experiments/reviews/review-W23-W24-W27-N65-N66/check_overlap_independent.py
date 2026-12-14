"""Independent referee check of W23 section 2 (N66) and W27.
Own DP (numpy arrays over height x cost), own fee audit, own capacity, own fill,
own rational log brackets.  Only the greedy fee allocation is imported from the
author's overlap.py, because any allocation that passes the budget audit is valid
and the totals depend on that particular choice."""
import sys, time, bisect
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '../w24')
import overlap as A

V = 2**60
S, T = 512, 2624
ROWS = {41: (103768467013, 65470613321, 114208327604, 72057431991, 2331, 2325),
        44: (1193652440098, 753110839881, 217976794617, 137528045312, 27470, 27402)}

def phi_list():
    out = [0]; h = 0
    while out[-1] < T:
        h += 1
        out.append(min(T, out[-1] + (256 * (2**h - 1)) // 2**h))
    return out

def P(x):  # max(1/2, degree-9 Taylor polynomial of exp(-0.69315 x)), Horner form
    t = F(69315, 100000) * x
    acc = F(1)
    for k in range(9, 0, -1):
        acc = 1 - t * acc / k
    return max(F(1, 2), acc)

def cuts_cells(p, q, n):
    c = sorted({(-j * p) % q for j in range(n + 1)})
    return list(zip(c, c[1:] + [q]))

def my_unshared(p, q, n, z, w, j, H):
    l = (z + j * p) % q
    r = l + (w - z)
    assert r <= q
    return int(S * P(F(r, q)) * (1 - F(1, 2**H)))

def audit(p, q, n, fees, Hmax):
    cells = cuts_cells(p, q, n)
    lefts = [z for z, _ in cells]
    dest = sorted({(j * p) % q for j in range(-n, n + 1)}) + [q]
    worst = None
    checked = 0
    for u, v in zip(dest, dest[1:]):
        keys = []
        for j in range(1, n + 1):
            src = (u - j * p) % q
            k = bisect.bisect_right(lefts, src) - 1
            z, w = cells[k]
            assert z <= src and src + (v - u) <= w, "destination piece straddles a source cell"
            keys.append((z, j))
        Pv = P(F(v, q))
        for H in range(Hmax):
            budget = int(n * S * Pv * (1 - F(1, 2**H)))
            used = sum(fees[key][H] for key in keys)
            assert used <= budget, (u, v, H, used, budget)
            slack = budget - used
            worst = slack if worst is None else min(worst, slack)
            checked += 1
    return checked, worst, len(dest) - 1

def width(p, q, cap, z, w):
    d = F(69315, 100000); x = F(w, q)
    return int(cap * V * (d * F(w - z, q) * (1 + d * x + (1 - d) * x * x) + F(12, q)))

def cell_hist(p, q, n, cap, z, w, fees, phi, pairs=False):
    start = len(phi) - 1           # starting heights with phi < T
    ph = phi + [T] * (n + 2)
    Hn = start + n + 1
    f = [(z + j * p) // q for j in range(n + 1)]
    # state arrays: [firstkind][height][cost]; firstkind collapsed when pairs is False
    K = 4 if pairs else 1
    cur = np.zeros((K, Hn, T), dtype=np.int64)
    out = np.zeros((K, 4, Hn, T), dtype=np.int64) if pairs else None
    for h in range(start):
        cur[0, h, 0] = 1
    for j in range(1, n + 1):
        dj = f[j] - f[j - 1]
        assert dj in (1, 2)
        fee = fees[z, j]
        nxt = np.zeros_like(cur)
        for h in range(Hn):
            for kk in range(K):
                row = cur[kk, h]
                if not row.any():
                    continue
                for H in range(min(h + dj, Hn)):
                    sh = fee[H] + ph[h] - ph[H]
                    assert sh >= 0
                    if sh >= T:
                        continue
                    if pairs and j == 1:
                        tgt = 2 * (h > 0) + (H > 0)
                    else:
                        tgt = kk
                    if pairs and j == n:
                        out[tgt, 2 * (h > 0) + (H > 0), H, sh:] += row[:T - sh]
                    else:
                        nxt[tgt, H, sh:] += row[:T - sh]
        cur = nxt
        assert cur.max() < 2**61 and (out is None or out.max() < 2**61)
    W = width(p, q, cap, z, w)
    def slots(H):
        e = f[n] - H + 1
        assert e >= 0
        m = 1 + W // 2**e
        return m - m // 3
    sl = [slots(H) for H in range(Hn)]
    if not pairs:
        hist = [0] * T
        for H in range(Hn):
            r = cur[0, H]
            for c in np.nonzero(r)[0]:
                hist[c] += int(r[c]) * sl[H]
        return hist
    res = {}
    for a in range(4):
        for b in range(4):
            hist = [0] * T
            for H in range(Hn):
                r = out[a, b, H]
                for c in np.nonzero(r)[0]:
                    hist[c] += int(r[c]) * sl[H]
            res[a, b] = hist
    return res

def fill(hist, size, cap_cost=T):
    total = 0
    for c, v in enumerate(hist):
        take = min(size, v)
        total += take * c
        size -= take
        if not size:
            break
    return total + size * cap_cost

def fill_pairs(hists, size, credit):
    d = max(credit) - min(credit)
    stop = T - d
    items = {}
    for (a, b), hist in hists.items():
        sh = credit[a] - credit[b]
        for c, v in enumerate(hist):
            if v and c + sh < stop:
                items[c + sh] = items.get(c + sh, 0) + v
    total = 0
    for c in sorted(items):
        take = min(size, items[c])
        total += take * c
        size -= take
        if not size:
            break
    return total + size * stop

# own log brackets: ln2 = sum 1/(k 2^k); ln(3/2) = sum 1/(k 3^k)
def ln2_br(N=400):
    s = sum(F(1, k * 2**k) for k in range(1, N + 1))
    return s, s + F(1, (N + 1) * 2**N)
def ln32_br(N=300):
    s = sum(F(1, k * 3**k) for k in range(1, N + 1))
    return s, s + F(3, 2 * (N + 1) * 3**(N + 1))
L2 = ln2_br(); L32 = ln32_br(); L3 = (L2[0] + L32[0], L2[1] + L32[1])

def bound(p, q, n, J):
    """Upper bound on R * mean(D/x) from a fill total J (W23 section 2)."""
    delta_lo = p * L2[0] - q * L3[1]
    delta_hi = p * L2[1] - q * L3[0]
    assert delta_lo > 0
    eta = delta_hi + F(q, 3 * 2075 * V - 1)
    assert 4 * q * eta < 12 and n * S // 4 >= 2 * T
    U = F(J - 2 * n * T, n * S * q)
    mean = (1 / (2 * L2[0]) + F(1, q) - U) / (1 - 2 * eta)
    return F(q, 3 * V) / delta_lo * mean, mean

def brackets(a, b, p, q, C):
    ok = p * b - a * q == 1
    ok &= a * L2[1] < b * L3[0] and p * L2[0] > q * L3[1]       # a/b < log2 3 < p/q
    ok &= (p + a - 1) * L2[1] < (q + b) * L3[0]
    ok &= (F(p, q) + F(1, q * (q + b))) * L2[0] - L3[1] > F(1, 3 * C * V)
    return ok

if __name__ == '__main__':
    phi = phi_list()
    assert phi == A.potential(), "potential differs"
    for n, (a, b, p, q, cap, goal) in ROWS.items():
        t0 = time.time()
        Hmax = len(phi) + n
        cells = cuts_cells(p, q, n)
        assert cells == list(A.cells(p, q, n))
        fees_u = A.allocate(p, q, n, False)
        fees_s = A.allocate(p, q, n, True)
        # unshared fees equal my own formula; shared fees dominate them
        for (z, w) in cells:
            for j in range(1, n + 1):
                for H in range(Hmax):
                    assert fees_u[z, j][H] == my_unshared(p, q, n, z, w, j, H)
                    assert fees_s[z, j][H] >= fees_u[z, j][H]
                    if H >= 9 or H == 0:
                        assert fees_s[z, j][H] == fees_u[z, j][H]
                    if H >= 1:  # a rise to H is paid for
                        assert fees_u[z, j][H] >= phi[min(H, len(phi)-1)] - phi[min(H-1, len(phi)-1)] or phi[H-1] == T
        chk, worst, pieces = audit(p, q, n, fees_s, Hmax)
        chk_u, worst_u, _ = audit(p, q, n, fees_u, Hmax)
        print(f"n={n}: {len(cells)} cells, {pieces} destination pieces; budget audit {chk} checks, min slack shared {worst}, unshared {worst_u}", flush=True)
        Js = Ju = 0
        for (z, w) in cells:
            Js += fill(cell_hist(p, q, n, cap, z, w, fees_s, phi), w - z)
            Ju += fill(cell_hist(p, q, n, cap, z, w, fees_u, phi), w - z)
        for name, J in (("separate", Ju), ("shared", Js)):
            lim, mean = bound(p, q, n, J)
            print(f"  {name}: J={J}  R*mean < {float(lim):.6f}  mean < {float(mean):.6f}", flush=True)
        lim, _ = bound(p, q, n, Js)
        assert lim < goal and brackets(a, b, p, q, goal)
        smallest = next(C for C in range(2075, goal + 1) if C > lim and brackets(a, b, p, q, C))
        print(f"  smallest integer level proved by the shared count: {smallest} (claimed {goal}); brackets at {goal}: True", flush=True)
        # W27 pair credits
        credit = {41: [0, -64, 96, -16], 44: [-16, -32, 64, 0]}[n]
        dsp = max(credit) - min(credit)
        Jp = Jz = 0
        for (z, w) in cells:
            hs = cell_hist(p, q, n, cap, z, w, fees_s, phi, pairs=True)
            Jz += fill_pairs(hs, w - z, [0] * 4)
            Jp += fill_pairs(hs, w - z, credit)
        assert Jz == Js
        for tag, Jeff in (("W27 as written (J'-n d)", Jp - n * dsp), ("my rederived bound (J'+d)", Jp + dsp)):
            lim27, _ = bound(p, q, n, Jeff)
            print(f"  {tag}: J'={Jp} input={Jeff} R*mean < {float(lim27):.6f}", flush=True)
        lim27, _ = bound(p, q, n, Jp - n * dsp)
        g27 = {41: 2323, 44: 27387}[n]
        assert lim27 < g27 and brackets(a, b, p, q, g27)
        print(f"  W27 level {g27}: holds; {time.time()-t0:.1f}s", flush=True)
