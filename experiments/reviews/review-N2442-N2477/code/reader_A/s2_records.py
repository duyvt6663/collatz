"""Audit N2442, section 1: exhaustive check at small widths of
  (a) record bound  z = x_i < 2^R + i/3              (exact integers)
  (b) fibre bound   #{x : i record, q_i=k, x_i=z} <= 1 + i H/3   (exact)
  (c) multiplicity of residues mod 2^n among candidate z <= 3+4b
  (d) failing counts per (date, odd count) and in total vs the stated bounds.
Records: H_i = max_{j<=i} H_j, tested only if i <= 12b and H_i <= Y."""
import sys, math
from collections import Counter, defaultdict
from fractions import Fraction

ALPHA = math.log2(3)
US = (0.25, 0.5, 1.0, 1.5, 2.0, 3.0)

def run(b):
    Y = 1 << b
    IREC = 12*b
    STEPS = 13*b + 1
    pow3 = [3**k for k in range(STEPS+2)]
    fibre = Counter()                       # (i,k,z) -> number of starts having this record
    zs = defaultdict(set)                   # (i,k) -> set of z
    failcnt = {u: Counter() for u in US}    # u -> (i,k) -> number of failing starts
    failz = {u: defaultdict(set) for u in US}
    bad = {u: 0 for u in US}
    worst_slack = None                      # max of z - (2^R + i/3)  (must be < 0)
    nrec_total = 0
    max_rec_date = 0
    near_tie = 0
    for x in range(1, Y):
        vs = [0]*(STEPS+1); qs = [0]*(STEPS+1)
        v = x; q = 0
        for i in range(STEPS+1):
            vs[i] = v; qs[i] = q
            if v & 1:
                q += 1; v = (3*v+1) >> 1
            else:
                v >>= 1
        isbad = {u: False for u in US}
        bi, bq = 0, 0                       # current record holder (date, count)
        for i in range(0, IREC+1):
            k = qs[i]
            # H_i >= H_bi  <=>  2^i 3^bq >= 2^bi 3^k
            if i == 0 or (pow3[bq] << (i-bi)) >= pow3[k]:
                bi, bq = i, k
            else:
                continue
            # H_i <= Y  <=> 2^i <= 2^b 3^k
            if (1 << i) > (pow3[k] << b):
                continue
            nrec_total += 1
            max_rec_date = max(max_rec_date, i)
            z = vs[i]
            # (a)  (3z - i) 2^i < 3 * 2^b * 3^k
            lhs = (3*z - i) << i
            rhs = 3 * (pow3[k] << b)
            assert lhs < rhs, ("record bound fails", b, x, i, k, z)
            # also the sharper  H z <= x + k H/3
            assert 3*(z << i) <= 3*x*pow3[k] + k*(1 << i)
            fibre[(i, k, z)] += 1
            zs[(i, k)].add(z)
            n = b - i + pow3[k].bit_length() - 1
            assert n >= 0
            if n == 0:
                continue
            R = b - i + ALPHA*k
            assert n <= R < n+1 + 1e-12
            m2 = 0
            for l in range(1, n+1):
                dv = 2*(qs[i+l]-k) - l
                if dv*dv > m2: m2 = dv*dv
            for u in US:
                thr = 4*u*R
                if abs(m2 - thr) < 1e-9 and k > 0:
                    near_tie += 1
                if m2 > thr:               # |q_{i+l}-q_i-l/2| > sqrt(uR) for some l
                    failcnt[u][(i, k)] += 1
                    failz[u][(i, k)].add(z)
                    isbad[u] = True
        for u in US:
            bad[u] += isbad[u]
    # (b) fibre bound, exact
    worst_fibre = 0.0
    for (i, k, z), c in fibre.items():
        assert (c-1)*3*pow3[k] <= i*(1 << i), ("fibre bound fails", b, i, k, z, c)
        H = (1 << i)/pow3[k]
        worst_fibre = max(worst_fibre, c/(1 + i*H/3))
    # (c) multiplicity
    worst_mult_obs = 0
    worst_mult_theory = 0
    for (i, k), S in zs.items():
        n = b - i + pow3[k].bit_length() - 1
        cnt = Counter(z % (1 << n) for z in S)
        worst_mult_obs = max(worst_mult_obs, max(cnt.values()))
        M = Fraction(pow3[k] << b, 1 << i) + Fraction(i, 3)       # 2^R + i/3
        assert max(S) < M
        nint = math.ceil(M) - 1                                  # integers 1 <= z < M
        worst_mult_theory = max(worst_mult_theory, -(-nint // (1 << n)))
    assert worst_mult_obs <= 3+4*b and worst_mult_theory <= 3+4*b
    # theoretical multiplicity over ALL admissible (i,k), not only those realised
    wm_all = 0
    npairs_adm = 0
    for i in range(0, IREC+1):
        for k in range(0, i+1):
            if pow3[k] > (1 << i) or (1 << i) > (pow3[k] << b):   # need 1 <= H <= Y
                continue
            npairs_adm += 1
            n = b - i + pow3[k].bit_length() - 1
            M = Fraction(pow3[k] << b, 1 << i) + Fraction(i, 3)
            wm_all = max(wm_all, -(-(math.ceil(M)-1) // (1 << n)))
    assert wm_all <= 3+4*b
    print("b=%2d: starts=%d, tested records=%d (latest record date %d <= 12b=%d), distinct (i,k) realised=%d, admissible=%d"
          % (b, Y-1, nrec_total, max_rec_date, IREC, len(zs), npairs_adm))
    print("      (a) z < 2^R + i/3 at every record: OK   (b) fibre <= 1+iH/3: OK, max fibre/(1+iH/3) = %.4f"
          % worst_fibre)
    print("      (c) max multiplicity of a residue mod 2^n: observed %d, interval count (realised pairs) %d, (all admissible pairs) %d, claimed <= 3+4b = %d"
          % (worst_mult_obs, worst_mult_theory, wm_all, 3+4*b))
    npairs = (IREC+1)*(IREC+2)//2
    for u in US:
        worst = 0.0; worst_z = 0.0; tot_fine = 0.0
        for i in range(0, IREC+1):
            for k in range(0, i+1):
                if pow3[k] > (1 << i) or (1 << i) > (pow3[k] << b):
                    continue
                n = b - i + pow3[k].bit_length() - 1
                H = (1 << i)/pow3[k]
                bz = 2*n*math.exp(-2*u)*(3+4*b)*(1 << n)           # failing candidate z
                fine = bz*(1 + i*H/3)                               # failing starts
                coarse = 2*b*(3+4*b)*(1+4*b)*math.exp(-2*u)*Y
                assert fine <= coarse*(1+1e-12)
                tot_fine += fine
                f = failcnt[u].get((i, k), 0)
                fz = len(failz[u].get((i, k), ()))
                if f:
                    assert fz <= bz and f <= fine, ("count bound fails", b, u, i, k, f, fine)
                    worst = max(worst, f/fine); worst_z = max(worst_z, fz/bz)
        coarse_total = npairs*2*b*(3+4*b)*(1+4*b)*2.0**(-2*u)*Y
        print("      u=%.2f: bad starts=%6d (%.4f of all); max over (i,k) of failing/bound = %.4f (z-level %.4f); "
              "sum of fine bounds = %.3g; draft's O(b^5 2^-2u Y) with explicit const = %.3g; near-ties=%d"
              % (u, bad[u], bad[u]/(Y-1), worst, worst_z, tot_fine, coarse_total, near_tie))
        assert bad[u] <= tot_fine <= coarse_total

for b in [int(a) for a in sys.argv[1:]] or [6, 8, 10, 12, 14]:
    run(b)
