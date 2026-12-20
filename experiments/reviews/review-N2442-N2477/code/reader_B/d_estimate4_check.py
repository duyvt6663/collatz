"""Audit N2477: exact small-box values of the quantities in (4) and in the averaged form of (3),
plus an independent recomputation of the table 'Small checks on the definitions'.
All starts 1<=x<2^b are carried individually (no merging), the 1-2 cycle is carried throughout."""
import math, sys
import numpy as np
alpha = math.log2(3); d = 1 - alpha / 2
delta = 2 / math.log2(3 + 1 / 4096) - 1
table = {10: (48, 1480, 52), 12: (57, 6270, 249), 14: (67, 23174, 205), 16: (77, 73058, -1083)}
print(" b    a   L   sum S_b  sumS_5b  sum(S_5b-S_a)   E|S_a|  Elog2z  (4)/sqrt(b ln(b+1))  (4)/sqrt b    E[H]   p_b   D(5b)   lower(avg 3)  upper(avg 3)")
for b in [int(s) for s in sys.argv[1:]] or [8, 10, 12, 14, 16, 18, 20, 22]:
    Y = 1 << b
    a = math.floor(b / d)
    assert a * d < b < (a + 1) * d
    n = 5 * b; L = n - a
    X = np.arange(1, Y, dtype=np.int64)
    S = np.zeros(Y - 1, dtype=np.int32)
    tau = np.full(Y - 1, -1, dtype=np.int64)
    Sb = Sa = Xa = None
    for t in range(n + 1):
        if t == b: Sb = int(S.sum())
        if t == a: Sa = S.copy(); Xa = X.copy()
        new = (X == 1) & (tau < 0); tau[new] = t
        if t == n: break
        odd = (X & 1).astype(bool)
        S += np.where(odd, 1, -1).astype(np.int32)
        X = np.where(odd, (3 * X + 1) // 2, X // 2)
        assert int(X.max()) < 2**61
    never = tau < 0                         # not at 1 by date 5b
    # every start here does reach 1 (checked separately up to 2^20 in a_floor_check.py); get exact tau for stragglers
    for i in np.nonzero(never)[0]:
        y = int(X[i]); t = n
        while y != 1:
            y = y // 2 if y % 2 == 0 else (3 * y + 1) // 2; t += 1
        tau[i] = t
    H = np.minimum(L, np.maximum(tau - a, 0))
    tot = int(S.sum()); late = int((S - Sa).sum())
    EabsSa = float(np.abs(Sa).mean()); Elog = float(np.log2(Xa.astype(np.float64)).mean()); ESa = float(Sa.mean())
    EH = float(H.mean()); D5 = tot / (Y - 1)
    lower = ESa + delta * EH - 2 * Elog - 2001
    upper = ESa + EH + 1
    assert Sb == b, "first b steps must contribute exactly b"
    assert lower <= D5 <= upper
    q = EabsSa + Elog
    note = ""
    if b in table:
        assert table[b] == (a, tot, late), (table[b], a, tot, late); note = "  table row reproduced"
    print(f"{b:2d} {a:4d} {L:3d} {Sb:8d} {tot:8d} {late:10d}     {EabsSa:7.3f} {Elog:7.3f}  {q/math.sqrt(b*math.log(b+1)):10.4f}  {q/math.sqrt(b):12.4f} {EH:9.5f}  0.0  {D5:7.4f}  {lower:10.3f}  {upper:10.3f}{note}")
