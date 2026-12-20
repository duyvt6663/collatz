"""Shared helpers for the section 2/3 audit of N2442 (independent re-implementation)."""
import math
import numpy as np

ALPHA = math.log2(3)
D = 1 - ALPHA/2

def sparse(arr, f):
    N = len(arr)
    levels = max(1, N.bit_length())
    tab = np.empty((levels, N), dtype=arr.dtype)
    tab[0] = arr
    k, lev = 1, 1
    while 2*k <= N:
        m = N - 2*k + 1
        tab[lev, :m] = f(tab[lev-1, :m], tab[lev-1, k:k+m])
        k *= 2; lev += 1
    return tab

def rquery(tab, l, r, f):
    length = (r - l + 1).astype(np.int64)
    j = np.zeros_like(length)
    t = length.copy()
    while True:                      # exact floor(log2(length))
        big = t > 1
        if not big.any(): break
        j[big] += 1; t[big] >>= 1
    return f(tab[j, l], tab[j, r - (np.int64(1) << j) + 1])

def records_and_ustar(q, b):
    """q: int array, q[i] = number of odd steps before date i (length >= 13b+1).
    Returns h, record mask, tested record dates, and
    ustar = max over tested records of max_{1<=l<=n} (q_{i+l}-q_i-l/2)^2 / R
    (the start is 'good' for a given u  <=>  ustar <= u)."""
    N = len(q)
    idx = np.arange(N, dtype=np.int64)
    h = idx - ALPHA*q
    cm = np.maximum.accumulate(h)
    rec = h >= cm
    G2 = (2*q - idx).astype(np.int64)                     # 2*(q_j - j/2)
    tmax = sparse(G2, np.maximum); tmin = sparse(G2, np.minimum)
    cand = np.nonzero(rec[:12*b+1] & (h[:12*b+1] <= b))[0]
    R = b - h[cand]
    n = np.floor(R).astype(np.int64)
    keep = n >= 1
    ci, Ri, ni = cand[keep], R[keep], n[keep]
    assert (ci + ni < N).all()
    hi = rquery(tmax, ci+1, ci+ni, np.maximum) - G2[ci]
    lo = G2[ci] - rquery(tmin, ci+1, ci+ni, np.minimum)
    dev2 = np.maximum(hi, lo).astype(np.float64)          # = 2*max|q_{i+l}-q_i-l/2|
    ratios = dev2*dev2/(4*Ri)
    k = int(np.argmax(ratios)) if len(ratios) else -1
    ustar = float(ratios[k]) if k >= 0 else 0.0
    return h, rec, cand, ustar

def chain_check(q, h, rec, b, u, logx=None, tol=1e-7):
    """Follow section 2 literally and assert every claim made there (and section 3's
    pointwise bounds when logx = log2(x_i) is supplied)."""
    L = 26*math.sqrt(b*u)
    Lsharp = ALPHA/(1-math.sqrt(0.88))*math.sqrt(b*u)
    i, R = 0, b - h[0]
    blocks, min_gain_ratio, max_shrink, inspected = 0, float('inf'), 0.0, 0
    sum_sqrt = math.sqrt(u*R)
    while R > 400*u:
        n = int(math.floor(R))
        assert i <= 12*b and h[i] <= b + tol and rec[i], "test not available"
        ip = i + int(np.argmax(h[i:i+n+1]))
        gain = h[ip] - h[i]
        assert rec[ip], "chosen date is not a global record"
        assert gain >= D*n - ALPHA*math.sqrt(u*R) - tol, "(3) at l=n violated?"
        assert gain > D*(R-1) - ALPHA*math.sqrt(u*R) - tol
        assert gain > 0.12*R, "gain <= .12R"
        assert gain <= n + tol
        Rn = b - h[ip]
        assert Rn >= -tol, "R became negative"
        assert Rn <= 0.88*R + tol
        inspected = max(inspected, i + n)
        assert i + n < 9*b
        min_gain_ratio = min(min_gain_ratio, gain/R)
        max_shrink = max(max_shrink, Rn/R)
        i, R = ip, Rn
        blocks += 1
        sum_sqrt += math.sqrt(u*R)
    tau = i
    assert tau <= b/0.12 + tol
    assert h[tau] >= b - 400*u - tol
    assert rec[tau]
    idx = np.arange(tau+1)
    dev = np.abs(h[:tau+1] - D*idx)
    assert h[:tau+1].max() <= b + tol, "h_i <= b fails"
    assert dev.max() <= Lsharp + tol, "(4) fails"
    assert dev.max() <= L
    assert D*tau >= b - 400*u - L - tol
    out = dict(blocks=blocks, tau=tau, tau_over_b=tau/b, inspected_over_b=inspected/b,
               min_gain_ratio=min_gain_ratio, max_shrink=max_shrink,
               maxdev_over_sqrt_bu=float(dev.max())/math.sqrt(b*u), R_tau=b-h[tau])
    if logx is not None:
        lx = logx[:tau+1]
        # section 3: x_i < (1+4b) 2^{b-di+L} for all i <= tau
        slack = lx - (math.log2(1+4*b) + b - D*idx + L)
        assert slack.max() < 0, "x_i bound of section 3 fails"
        # the sharper form actually delivered by (2) and h_j <= b:  x_i < (1+i/3) 2^{b-h_i}
        slack2 = lx - (np.log2(1 + idx/3.0) + b - h[:tau+1])
        assert slack2.max() < tol, "x_i < (1+i/3) Y/H_i fails"
        # what one would get from H_j <= 2^{dj+L} alone: 2^{b-di+L} + (i/3) 2^{2L}  (not needed)
        assert lx[tau] < math.log2(1+4*b) + 400*u, "x_tau bound fails"
        # x_tau < 2^R + tau/3
        assert lx[tau] < math.log2(2.0**min(b - h[tau], 1000) + tau/3) + tol if b - h[tau] < 1000 else True
        out.update(max_slack_x=float(slack.max()), max_slack_x_sharp=float(slack2.max()),
                   logx_tau=float(lx[tau]))
    return out
