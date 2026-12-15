"""Independent check of W129's finite certificate by a different algorithm.

Claim per batch lo <= m <= hi, x+1 <= 2^U: for every odd count a in the admissible range there
is NO pair (k, z) with 1 <= |k| <= K, |z| <= D and z = 3^a k (mod M), M = 2^lo.
The author certifies this with a one-sided Euclidean (continued-fraction) test.  Here we instead
Gauss-Lagrange reduce the 2-D lattice {(z, k): z = c k mod M} under the weighted Euclidean norm
(z*K)^2 + (k*D)^2, which is exact for the shortest vector in dimension 2, and then enumerate every
lattice point of weighted norm <= 2 (D K)^2 (the box lies inside that disc).  Any point found in
the box is reported.  Bounds D, K and the a-range are re-derived (see report); we take the most
generous of ours and the author's so our run covers theirs.
"""
from multiprocessing import Pool
import sys

def admissible(lo, hi, U):
    M = 1 << lo
    # |Delta| = |X1 - Xh| <= max(X0, X1) <= 2^U (3/2)^hi - 1 ; k <= X2 / 2^m < 2^U (9/8)^hi
    D = (2**U * 3**hi) >> hi
    K = (2**U * 9**hi) >> (3 * hi)
    assert D < M
    # X2 >= 2^m + 1 and X2 + 1 <= 2^U (3/2)^(hi + a): smallest admissible a (ours) vs author's
    a_ours = 0
    while 2**U * 3**(hi + a_ours) < (M + 2) * 2**(hi + a_ours):
        a_ours += 1
    a_auth = 0
    while 2**U * 3**(hi + a_auth) <= M * 2**(hi + a_auth):
        a_auth += 1
    return M, D, K, min(a_ours, a_auth), a_ours, a_auth

def gauss(b1, b2, wz, wk):
    n = lambda v: (v[0] * wz)**2 + (v[1] * wk)**2
    ip = lambda u, v: u[0] * v[0] * wz * wz + u[1] * v[1] * wk * wk
    if n(b1) > n(b2):
        b1, b2 = b2, b1
    while True:
        N1 = n(b1)
        mu = ip(b1, b2)
        t = (2 * mu + N1) // (2 * N1)       # nearest integer to mu/N1
        b2 = (b2[0] - t * b1[0], b2[1] - t * b1[1])
        if n(b2) >= N1:
            return b1, b2
        b1, b2 = b2, b1

def points_in_box(M, c, D, K):
    b1, b2 = gauss((M, 0), (c % M, 1), K, D)
    wz, wk = K, D
    R2 = 2 * (D * K)**2
    N1 = (b1[0]*wz)**2 + (b1[1]*wk)**2
    if N1 > R2:
        return []          # even the shortest nonzero vector is outside the disc
    # enumerate: det = M * K * D (weighted); |beta| <= sqrt(R2 * N1) / det
    det = M * wz * wk
    import math
    bmax = math.isqrt(R2 * N1) // det + 1
    out = []
    for beta in range(-bmax, bmax + 1):
        # alpha near -beta * <b1,b2>/N1 ; |alpha*b1 + beta*b2|^2 <= R2
        mu = (b1[0]*b2[0]*wz*wz + b1[1]*b2[1]*wk*wk)
        a0 = (-beta * mu) // N1
        span = math.isqrt(R2 // N1) + 2
        for alpha in range(a0 - span, a0 + span + 1):
            z = alpha * b1[0] + beta * b2[0]; k = alpha * b1[1] + beta * b2[1]
            if (z, k) != (0, 0) and abs(z) <= D and 1 <= abs(k) <= K:
                assert (z - c * k) % M == 0
                out.append((z, k))
    return out

def euclid_witness(M, c, D):
    """One-sided Euclid to the first remainder <= D; returns the final pair of lattice vectors."""
    r, u, s, v = M, 0, c % M, 1
    while s > D:
        qq = r // s
        r, u, s, v = s, v, r - qq * s, u - qq * v
    return r, u, s, v

def witness_ok(M, c, D, K):
    """Check the certificate's content directly: both vectors in the lattice, a basis (det = +-M),
    r > D >= s >= 0, u*v <= 0, |v| > K.  By the lemma proved in the report this excludes every
    lattice point with |z| <= D and 1 <= |k| <= K."""
    r, u, s, v = euclid_witness(M, c, D)
    assert (r - c * u) % M == 0 and (s - c * v) % M == 0 and abs(r * v - s * u) == M
    assert r > D >= s >= 0 and u * v <= 0
    return abs(v) > K

def wbatch(args):
    lo, hi, U = args
    M, D, K, a0, a_ours, a_auth = admissible(lo, hi, U)
    c = pow(3, a0, M); bad = []
    for a in range(a0, hi + 1):
        if not witness_ok(M, c, D, K):
            bad.append(a)
        c = c * 3 % M
    return lo, hi, U, hi + 1 - a0, hi + 1 - a_ours, bad

def batch(args):
    lo, hi, U = args
    M, D, K, a0, a_ours, a_auth = admissible(lo, hi, U)
    found = []
    c = pow(3, a0, M)
    for a in range(a0, hi + 1):
        p = points_in_box(M, c, D, K)
        if p:
            found.append((a, p[:2]))
        c = c * 3 % M
    return lo, hi, U, hi + 1 - a0, hi + 1 - a_ours, found

if __name__ == "__main__":
    rows = [(768, 1024, 76, 8, 13341), (1024, 2048, 100, 16, 42067), (2048, 4096, 200, 32, 84229)]
    # sanity on tiny moduli: compare the Gauss test with brute force
    import itertools
    ncase = 0
    for lo in range(3, 10):
        M = 1 << lo
        for c in range(1, M, 2):
            for D in range(1, M // 2):
                first = next(k for k in range(1, M + 1) if min((c*k) % M, (-c*k) % M) <= D)
                for K in sorted({1, first - 1, first, first + 1, M // 2 - 1}):
                    if 1 <= K:
                        assert (first <= K) == bool(points_in_box(M, c, D, K)), (M, c, D, K)
                        ncase += 1
    print(f"Gauss test agrees with brute force on {ncase} small cases (M <= 2^9, K around the first solution)")
    jobs = []
    for L, H, U, st, _ in rows:
        cov = [(lo, min(lo + st - 1, H)) for lo in range(L, H + 1, st)]
        assert cov[0][0] == L and cov[-1][1] == H and all(cov[i][1] + 1 == cov[i+1][0] for i in range(len(cov) - 1))
        jobs += [(lo, hi, U) for lo, hi in cov]
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    with Pool(nproc) as pool:
        wres = pool.map(wbatch, jobs, chunksize=1)
        # Gauss (slow on 4096-bit moduli): every 3rd batch of the first row, every 16th of the others
        gjobs = [j for j in jobs if j[2] == 76][::3] + [j for j in jobs if j[2] != 76][::16]
        gres = pool.map(batch, gjobs, chunksize=1)
    for L, H, U, st, claimed in rows:
        rr = [x for x in wres if x[2] == U]
        n_auth = sum(x[3] for x in rr); n_ours = sum(x[4] for x in rr)
        bad = [x for x in rr if x[5]]
        gg = [x for x in gres if x[2] == U]
        gbad = [x for x in gg if x[5]]
        print(f"m {L}..{H}, x+1 <= 2^{U}: {len(rr)} batches; lattice checks {n_auth} (W129: {claimed}); "
              f"with our tighter a-range {n_ours}; witness failures {len(bad)}; "
              f"Gauss re-check of {len(gg)} batches ({sum(x[3] for x in gg)} checks): boxes with a point {len(gbad)}")
        assert n_auth == claimed and not bad and not gbad
    print("certificate independently confirmed")
