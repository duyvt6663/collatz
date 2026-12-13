"""Scan N13's own window/target family (w, T) with the 4T high-start charge.
Coefficient = A*(G - U*)/(1-12*delta), U* = (T - F/Q)/(16w + 4T), F = window_deficit(w, T).
Question: is N13's (44, 70) already near-optimal inside its own family?"""
import sys, time
from fractions import Fraction as F
from cycles import P, Q, UNIT, ln_bounds, window_deficit

l2, u2 = ln_bounds(2); l3, u3 = ln_bounds(3)
dlo, dhi = P*l2 - Q*u3, P*u2 - Q*l3
A_hi = F(Q) / (3*dlo*UNIT)

def coeff(w, T):
    Fd = window_deficit(w, T)
    U = (T - F(Fd, Q)) / (16*w + 4*T)
    return Fd, U, A_hi*(1/(2*l2) + F(1, Q) - U)/(1 - 12*dhi)

if __name__ == '__main__':
    pairs = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
    for w, T in pairs:
        t = time.time()
        Fd, U, c = coeff(w, T)
        print(w, T, Fd, float(U), float(c), round(time.time()-t, 1), flush=True)
