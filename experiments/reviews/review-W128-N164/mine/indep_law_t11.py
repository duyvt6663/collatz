# One more horizon (t = 11, 12 if fast) of the independent law, p = q, 3n+1 only; shows how slowly P(first meeting at exactly t) decays.
import math, time, indep_law as L
for t in (11,):
    t0=time.time(); tail, fm, err = L.law(t, L.q, 1)
    print(f"t={t} gain>=1..4 % = " + ' '.join(f'{100*tail[k]:.6f}' for k in range(1,5)) + f"  P(first meet at exactly t, gain>=0) = {fm:.6f}  ({time.time()-t0:.1f}s)")
