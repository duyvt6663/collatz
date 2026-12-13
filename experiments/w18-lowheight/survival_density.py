"""2-adic (heuristic) density that a uniform odd x in [B,2B) keeps x_j >= B for n odd steps.
Bins y0 = log2(x/B) into m bins; within a bin uses the conservative and generous thresholds,
giving lower/upper estimates. Word probability is 2^-S (Terras: exact for S <= ~70 bits).
est_count = density * B/2 is the expected number of such integers; compare with Q and 0.094 Q."""
import math
UNIT = 2**60; B = 2075*UNIT; Q = 137528045312
LOG3 = math.log2(3)

def density(nmax, m=64):
    lo = [0.0]*(nmax+1); hi = [0.0]*(nmax+1)
    for b in range(m):
        y_lo, y_hi = b/m, (b+1)/m
        wgt = (2**y_hi - 2**y_lo)   # share of x in [B,2B) with y0 in the bin
        for y, out in ((y_lo, lo), (y_hi, hi)):
            Smax = int(nmax*LOG3 + 2)
            mass = [0.0]*(Smax+2); mass[0] = 1.0
            for j in range(1, nmax+1):
                new = [0.0]*(Smax+2); G = 0.0
                cap = math.floor(j*LOG3 + y)   # need S_j <= j log2 3 + y0
                for S in range(1, min(cap, Smax)+1):
                    G = (G + mass[S-1])/2
                    new[S] = G
                mass = new
                out[j] += wgt*sum(mass)
    return lo, hi

if __name__ == '__main__':
    lo, hi = density(700)
    for n in (10, 20, 44, 60, 80, 100, 150, 200, 250, 300, 350, 400, 500, 600, 700):
        print(n, f"{lo[n]:.3e} {hi[n]:.3e}  est_count/Q {lo[n]*B/2/Q:.3e} .. {hi[n]*B/2/Q:.3e}")
