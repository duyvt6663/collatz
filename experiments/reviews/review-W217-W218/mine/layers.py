# Exact first-arrival layers L_i(Y) (W217 section 1 definition) for 3x+1 and its 3x-1 mirror,
# plus an empirical check of W217 sections 3-5 on the actual construction at b = 20.
import sys, math
import numpy as np
alpha = math.log2(3); f = alpha-1; g = 1-alpha/2; Cs = alpha/(2-alpha)

def step(v, sign):
    odd = (v & 1) == 1
    out = v >> 1
    out[odd] = (3*v[odd] + sign) >> 1
    return out

def layers(Y, sign, N, keep=False):
    """Return sizes |L_i| for i=0..N (stops when empty) and optionally (values, starts) per layer."""
    cur = np.arange(1, Y+1, dtype=np.int64); st = cur.copy()
    seen = cur.copy()                      # sorted union of earlier layers
    sizes = [Y]; kept = [(cur, st)] if keep else None
    for i in range(1, N+1):
        nv = step(cur, sign)
        assert nv.max() < 2**62
        mask = nv > Y                      # every state <= Y is in L_0
        nv = nv[mask]; ns = st[mask]
        nv, idx = np.unique(nv, return_index=True); ns = ns[idx]
        new = ~np.isin(nv, seen, assume_unique=True)
        cur = nv[new]; st = ns[new]
        sizes.append(len(cur))
        if keep: kept.append((cur, st))
        if len(cur) == 0: break
        seen = np.union1d(seen, cur)
    return sizes, kept

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'sizes':
        Cs_list = [1, 2, 3, 3.8, 5, 7, 9]
        maps = {'plus': ((1, '3x+1'),), 'minus': ((-1, '3x-1'),)}[sys.argv[2]]
        for sign, name in maps:
            for b in (14, 16, 18, 20):
                Y = 2**b + 2**(b-1) // 3       # a cutoff inside the band
                sizes, _ = layers(Y, sign, 20*b)
                last = len(sizes)-1 if sizes[-1] else len(sizes)-2
                row = " ".join("C=%g:%d" % (C, sizes[int(C*b)] if int(C*b) < len(sizes) else 0) for C in Cs_list)
                print("%s b=%d Y=%d  last nonempty layer %d (= %.2f b)  %s" % (name, b, Y, last, last/b, row))
                sys.stdout.flush()
    elif mode == 'construction':
        # W217 sections 3-5: rho, C, C' from the command line, with max(1-rho,C) < C' < C_*(1-rho)
        b = int(sys.argv[2]); rho = float(sys.argv[3]); C = float(sys.argv[4]); Cp = float(sys.argv[5])
        Y = 2**b + 2**(b-1)//3; r = int(rho*b); m = b - r
        assert max(1-rho, C) < Cp < Cs*(1-rho)
        n = int(Cp*b); j = n - m; c = int(C*b)
        print("rho=%g C=%g C'=%g  Delta*b = %.2f bits" % (rho, C, Cp, (f*(1-rho)-g*(Cp-1+rho))*b))
        sizes, kept = layers(Y, 1, n + 2, keep=True)
        def lookup(z):
            for i, (vals, sts) in enumerate(kept):
                p = np.searchsorted(vals, z)
                if p < len(vals) and vals[p] == z: return i, int(sts[p])
            return None
        class _F(dict):
            def __missing__(self, z): return lookup(z)
        first = _F()
        def T(x): return (3*x+1)//2 if x % 2 else x//2
        ds = [d for d in range(1, 2**(r+1)+1) if 7*Y <= 8*(2**m*d-1) <= 8*Y]
        stats = {'genuine (s=n)': 0, 'competitor k>0': 0}
        ks = {}; worst_off = 0; prefix_ok = 0; prefix_tot = 0; below_c = 0; dests = set(); at_c = set()
        for d in ds:
            x = 2**m*d - 1; z = x
            for _ in range(n): z = T(z)
            s, u = first[z]
            k = n - s
            if s == 0:
                stats['returned to <= Y'] = stats.get('returned to <= Y', 0) + 1; continue
            if s <= c: below_c += 1
            if k == 0:
                stats['genuine (s=n)'] += 1
            else:
                stats['competitor k>0'] += 1; ks[k] = ks.get(k, 0) + 1
                if k >= m: stats['competitor k>=m'] = stats.get('competitor k>=m', 0) + 1
                D = round(math.log((u/x)*2**k, 3))
                assert D >= 1
                p = max(m-k, 0)
                if k < m:
                    off = u - 3**D*2**p*d
                else:
                    off = u - (3**D*d >> (k-m))
                worst_off = max(worst_off, abs(off))
                if k < m:
                    prefix_tot += 1
                    hu, hh, ok = u, off, True
                    for _ in range(p):
                        if hu % 2 != hh % 2: ok = False
                        hu = T(hu); hh = (3*hh+1)//2 if hh % 2 else hh//2
                    prefix_ok += ok
            # value of a shortest path at date c (W217 section 5)
            if s > c:
                w = u
                for _ in range(c): w = T(w)
                at_c.add(w)
            dests.add(z)
        print("b=%d Y=%d r=%d m=%d n=%d j=%d floor(Cb)=%d; %d constructed starts, %d distinct destinations" % (b, Y, r, m, n, j, c, len(ds), len(dests)))
        print("first-arrival status of z=T^n(x):", stats, " steps saved k:", dict(sorted(ks.items())))
        print("competitors: max |u - 3^D 2^(m-k) d| = %d (b=%d); first p parities of u equal those of h in %d of %d cases with k<m" % (worst_off, b, prefix_ok, prefix_tot))
        print("destinations whose first arrival is at or before floor(Cb): %d; distinct new values in L_floor(Cb) obtained: %d (layer size %d)" % (below_c, len(at_c), sizes[c]))
