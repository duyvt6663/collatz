"""Scope check (reviewer): W56 excludes only SHORTER rivals with a LARGER multiplier.  The general meeting
lemma of review-W52-W53-N89 section 3 also counts a smaller start whose passing path runs THROUGH z
(meeting at z itself, n = 0, needs only P_y(m) >= 1).  Such witnesses depend on z mod powers of 3, which
a parity word cannot fix.  Count them among integer starts realising one allowed W56 prefix.
"""
from own_shortcut import DIG, step, realise
def through(z, depth=8):
    """smaller passing starts y whose path reaches z within depth steps (inverse search)"""
    out = []
    stack = [(z, 0, 0, [])]
    while stack:
        v, m, b, path = stack.pop()
        if m and v < z:
            # check y = v passes every step up to arrival at z
            x, a, ok = v, 0, True
            for j in range(1, m+1):
                a += x & 1; x = step(x, 1)
                if 3**a <= 1 << j: ok = False; break
            if ok and x == z: out.append((v, m, b)); 
        if m == depth: continue
        stack.append((2*v, m+1, b, path))
        if (2*v - 1) % 3 == 0:
            u = (2*v - 1)//3
            if u > 0 and u & 1: stack.append((u, m+1, b+1, path))
    return out
w = 'AAAB' + 'BAB'*3
bits = ''.join(DIG[c] for c in w)
N = 3000; hit = 0; byres = {}
for h in range(N):
    z = realise(bits, 1, h)
    t = through(z)
    r = z % 9
    byres.setdefault(r, [0, 0]); byres[r][0] += 1
    if t: hit += 1; byres[r][1] += 1
print('word', w, ':', hit, 'of', N, 'integer starts (lifts h < %d) have a smaller passing start running through them (depth <= 8)' % N)
print('by z mod 9: {residue: [starts, with witness]}', dict(sorted(byres.items())))
