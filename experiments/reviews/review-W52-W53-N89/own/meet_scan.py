"""Independent check (review of W52/W53/N89).
Exhaustive integer scan of meetings between passing prefixes.
For every odd z <= N, walk z's passing prefix (multiplier 3^A_j/2^j > 1 at every j <= n)
and look up every smaller start y whose passing prefix visits the same value V.
A meeting (y at step m with a_y odd steps, z at step n with a_z) is a *domination witness*
when rho = 3^(a_y-a_z) * 2^(n-m) >= 2^max(0, n-m)  (generalised W52 lemma).
W52's lemma is the case a_y == a_z, n > m.  Every witness is re-checked: tau(y) >= tau(z).
Witnesses are classified by type; residue classes mod 8 / 16 are reported."""
import sys
from collections import Counter, defaultdict

def tau(x, cap=5000):
    a = 0; num = 1
    for j in range(1, cap + 1):
        if x & 1:
            x = (3 * x + 1) >> 1; num *= 3
        else:
            x >>= 1
        if num < (1 << j):
            return j
    return None  # censored

def passing_states(x):
    """(value, step, odd count) for every step j >= 1 that x passes."""
    out = []; a = 0; num = 1; j = 0
    while True:
        j += 1
        if x & 1:
            x = (3 * x + 1) >> 1; a += 1; num *= 3
        else:
            x >>= 1
        if num < (1 << j):
            return out
        out.append((x, j, a))

def classify(z, y, m, ay, n, az):
    if n == 0:
        return 'through'      # y's passing prefix visits z itself
    if ay == az and n > m:
        return 'sameA_rel' if z + 1 == (y + 1) << (n - m) else 'sameA_other'
    if ay == az and n == m:
        return 'sameA_sameLen'
    if ay > az:
        return 'moreOdd'
    return 'other'

def main(N):
    seen = defaultdict(list)       # value -> [(y, m, a_y)]
    T = {}
    kinds = Counter(); zkinds = Counter(); byres = defaultdict(Counter)
    examples = defaultdict(list); bad = 0
    r3 = Counter(); best = [0]; recs = []; records_check = True; ex3 = []
    for z in range(1, N + 1, 2):
        st = passing_states(z)
        T[z] = len(st) + 1
        found = set(); ex3.clear()
        for (V, n, az) in [(z, 0, 0)] + st:
            for (y, m, ay) in seen.get(V, ()):
                d = n - m
                if ay < az: continue
                if 3 ** (ay - az) * 2.0 ** d < 2.0 ** max(0, d):  # exact for small ints
                    continue
                k = classify(z, y, m, ay, n, az)
                kinds[k] += 1; found.add(k)
                if T[y] < T[z]: bad += 1
                if z % 8 == 3: ex3.append((z, y, V, m, ay, n, az, T[y], T[z]))
                if len(examples[k]) < 6:
                    examples[k].append((z, y, V, m, ay, n, az, T[y], T[z]))
        if 'through' in found:
            found = {'through'} | ({'sameA_rel', 'sameA_other', 'sameA_sameLen'} & found)
        key = frozenset(found)
        zkinds[key] += 1
        byres[(z % 16, T[z] >= 6)][key] += 1
        if z % 8 == 3 and T[z] >= 6:
            r3[(z % 3, bool(found))] += 1
            if found and not ('through' in found) and len(examples['3mod8_nonthrough']) < 8:
                examples['3mod8_nonthrough'].append(next(e for e in ex3 if e[0] == z))
        if records_check and T[z] > best[0]:
            best[0] = T[z]; recs.append((z, T[z], sorted(found)))
        for (V, n, az) in st:
            seen[V].append((z, n, az))
    print('N', N, 'violations of tau(y)>=tau(z):', bad)
    print('witness pairs by type', dict(kinds))
    print('z by set of witness types:')
    for k, v in sorted(zkinds.items(), key=lambda t: -t[1]):
        print('  ', sorted(k), v)
    print('by z mod 16 (and whether tau(z)>=6):')
    for r in sorted(byres):
        print('  ', r, {tuple(sorted(k)): v for k, v in byres[r].items()})
    print('z = 3 mod 8 with tau>=6, by (z mod 3, has witness):', dict(r3))
    print('records (z, tau, witness types):', recs)
    for k, ex in examples.items():
        print('examples', k)
        for e in ex: print('    z=%d y=%d V=%d m=%d a_y=%d n=%d a_z=%d tau_y=%d tau_z=%d' % e)

if __name__ == '__main__':
    main(int(sys.argv[1]))
