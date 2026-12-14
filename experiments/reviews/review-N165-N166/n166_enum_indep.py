# Independent enumeration for N166: single shortcut steps backwards (not gaps),
# from several representatives of the class X0 mod 3^24.  Checks: no strict beat
# of P*=3^22/2^34 with <= 24 odd inputs, ties exactly {u,v} (shifted), and the
# length histogram of 24-odd lists (odd starts) with t<=59 is the same for every
# representative.  Also counts lengths 60..63 to test the 5*2^(t-37) tail bound.
import sys
from collections import Counter
X0 = 184775702690
TMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 59
def run(X):
    hist = Counter(); ties = set(); beats = 0
    # state: (y, d, t, last_was_odd)
    stack = [(X, 0, 0)]
    while stack:
        y, d, t = stack.pop()
        # y here is a state reached after t backward steps with d odd inverses
        if 3**d * 2**34 > 3**22 * 2**t: beats += 1
        if d == 22 and t == 34 and y % 2 == 1: ties.add(y)
        if t + (24 - d) > TMAX: continue
        # even inverse: new (t+1, d) needs t+1+24-d <= TMAX
        if t + 1 + (24 - d) <= TMAX: stack.append((2*y, d, t+1))
        # odd inverse (2y-1)/3, must be integer; it is then odd automatically
        if d < 24 and (2*y - 1) % 3 == 0:
            z = (2*y - 1)//3
            if d + 1 == 24: hist[t+1] += 1
            stack.append((z, d+1, t+1))
    return hist, ties, beats
res = {}
for j in (0, 1, 7, 10**6+3):
    X = X0 + 3**24*j
    h, ties, beats = run(X)
    u = 101157272571 + 9*2**34*j
    res[j] = (sorted(h.items()), sorted(ties), beats)
    print('j=%d beats=%d ties=%s expected=%s' % (j, beats, sorted(ties), [u, u+4]))
    assert beats == 0 and ties == {u, u+4}
assert len({str(r[0]) for r in res.values()}) == 1
h = dict(res[0][0])
print('histogram t: count (24 odd inputs, odd start):', sorted(h.items()))
if TMAX > 59:
    for t in range(60, TMAX+1):
        if t in h: print('t=%d count=%d bound 5*2^(t-37)=%d ok=%s' % (t, h[t], 5*2**(t-37), h[t] <= 5*2**(t-37)))
