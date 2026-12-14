"""Reviewer's instrumented check of W56's offset argument (3n+1, and the 3n-1 mirror).

Walk every inverse rival path back from the endpoint X_k of a full-block reference word, grouping the
rival's odd steps in pairs (group = 1 0^u 1 0^v read forward).  At each pair boundary with j pairs
undone and m rival steps undone, the saving is d = 3j - m.  Before any positive saving, whenever d = 0
record C = Y - X_{k-j}.  W56 says C is in {0, 2, 4} (from -2 < C < 6 and parity), that C = 4 never
occurs, and therefore no positive saving occurs.  We also record the first positive saving if any.
Pruning: a positive saving needs d to climb back by at most 1 per remaining pair.
"""
import itertools
from own_shortcut import DIG, step, realise

def blocks(word, s, h=0):
    bits = ''.join(DIG[c] for c in word)
    z = realise(bits, s, h)
    X = [z]; x = z
    for c in word:
        for _ in range(3): x = step(x, s)
        X.append(x)
    return X

def scan(word, s, h=0):
    k = len(word); X = blocks(word, s, h)
    Cs = {}; pos = []
    # state: v (rival state), m steps undone, b odds undone, last step odd?
    stack = [(X[k], 0, 0)]
    while stack:
        v, m, b = stack.pop()
        # children: even predecessor
        # the deficit bound: d = 3j - m at boundaries; future can add at most 1 per remaining pair
        d_now = 3*((b+1)//2) - m       # optimistic
        if d_now + (k - (b+1)//2) < 0: continue
        if 2*v > 0:
            stack.append((2*v, m+1, b))
        if (2*v - s) % 3 == 0:
            u = (2*v - s)//3
            if u > 0 and u & 1 and b < 2*k:
                b2, m2 = b+1, m+1
                if b2 % 2 == 0:        # pair boundary, u is the first odd input of the pair
                    j2 = b2 // 2; d2 = 3*j2 - m2; i = k - j2
                    if d2 > 0:
                        pos.append((word, j2, d2, u)); continue
                    if d2 == 0:
                        C = u - X[i]
                        Cs[(C, word[i-1] if i >= 1 else '-')] = Cs.get((C, word[i-1] if i >= 1 else '-'), 0) + 1
                stack.append((u, m2, b2))
    return Cs, pos

if __name__ == '__main__':
    for s, name in ((1, '3n+1'), (-1, '3n-1')):
        tot = {}; P = []
        n = 0
        for L in range(0, 9):
            for t in itertools.product('AB', repeat=L):
                t = ''.join(t)
                if 'AA' in t: continue
                for h in (0, 1):
                    Cs, pos = scan('AAAB' + t, s, h); n += 1
                    for kk, vv in Cs.items(): tot[kk] = tot.get(kk, 0) + vv
                    P += pos
        print(name, 'allowed words AAAB+tail (<=8), 2 lifts:', n, 'scans; C at d=0 (C, previous letter): count =', dict(sorted(tot.items())), '; positive savings:', len(P), flush=True)
        # controls outside the rule
        for w in ('AAAA' + 'B'*9 + 'AABB', 'AAAB' + 'AA' + 'B'*5, 'AAAB' + 'BBB' + 'AA' + 'BBB', 'AAAAAB' + 'B'*6):
            Cs, pos = scan(w, s, 0)
            print(name, 'control', w, 'C-values', dict(sorted(Cs.items())), 'first positive savings', pos[:2], flush=True)
