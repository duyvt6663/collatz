"""Independent check (review of W52/W53/N89): word-level scan keeping EVERY earlier
witness per key (W53's compress.py keeps only the first), plus same-length collisions.
A passing word of length n is a residue r mod 2^n whose first n multipliers 3^A_j/2^j all exceed 1.
Key = (a, endpoint mod 3^a).  For every key collision we compare the actual endpoints of the
least representatives and record the start relation."""
import sys
from collections import Counter, defaultdict

def main(L):
    words = [(1, 1, 0, 0)]   # (n, r, a, B) : length-1 passing word is r=1 (odd) a=1 B=1
    # length-1 word: x odd -> (3x+1)/2 ; B = 1 = 3^0 2^0
    seen = defaultdict(list)
    others = []; dom_mod8 = Counter(); only_other = []
    stats = Counter(); rel = Counter(); eqcheck = Counter(); dvals = Counter()
    for (n, r, a, B) in [(1, 1, 1, 1)]:
        seen[(a, (B * pow(2, -n, 3 ** a)) % 3 ** a)].append((n, r, B))
    cur = [(1, 1, 1, 1)]
    for n in range(2, L + 1):
        step = 1 << (n - 1)
        nxt = []
        for (_, r, a, B) in cur:
            for rr in (r, r + step):
                odd = ((3 ** a * rr + B) >> (n - 1)) & 1
                a2 = a + odd
                if 3 ** a2 > (1 << n):
                    nxt.append((n, rr, a2, 3 * B + step if odd else B))
        dominated = 0
        sameLen = defaultdict(list)
        for (n_, rr, a2, B2) in nxt:
            k = (a2, (B2 * pow(2, -n, 3 ** a2)) % 3 ** a2)
            E = (3 ** a2 * rr + B2) >> n
            hit = False; kinds_here = set()
            for (m, rv, Bv) in seen.get(k, ()):
                Ev = (3 ** a2 * rv + Bv) >> m
                c = (E - Ev) // 3 ** a2  # endpoint difference in units of 3^a (exact by key)
                assert (E - Ev) % 3 ** a2 == 0
                eqcheck[c == 0] += 1
                d = n - m
                if c == 0:
                    kind = 'z+1=2^d(y+1)' if rr + 1 == (rv + 1) << d else 'other'
                    rel[kind] += 1
                    if rv < rr: kinds_here.add(kind)
                    if kind == 'other':
                        others.append((n, rr, m, rv, a2, d, E))
                    dvals[d] += 1
                    hit = hit or rv < rr
            dominated += hit
            if hit:
                dom_mod8[rr % 8] += 1
                if kinds_here == {'other'}: only_other.append((n, rr))
            sameLen[k].append((rr, E))
        same_len_equal = sum(1 for v in sameLen.values() for i in range(len(v)) for j in range(i) if v[i][1] == v[j][1])
        for (n_, rr, a2, B2) in nxt:
            seen[(a2, (B2 * pow(2, -n, 3 ** a2)) % 3 ** a2)].append((n, rr, B2))
        print(n, len(nxt), dominated, 'same-length equal endpoints:', same_len_equal, flush=True)
        cur = nxt
    print('all earlier same-key witnesses: endpoint equal?', dict(eqcheck))
    print('relations among equal-endpoint witnesses:', dict(rel))
    print('time saved d:', dict(sorted(dvals.items())))
    print('dominated classes (all lengths, counted per length) by start mod 8:', dict(sorted(dom_mod8.items())))
    print('classes whose only witnesses use another relation:', only_other)
    for (n, z, m, y, a, d, E) in others:
        print('OTHER  z=%d (len %d, z mod 8=%d, z mod 16=%d)  y=%d (len %d)  a=%d d=%d endpoint=%d  y<z:%s  (z+1)/(y+1)=%.6f' % (n and z, n, z % 8, z % 16, y, m, a, d, E, y < z, (z + 1) / (y + 1)))

if __name__ == '__main__':
    main(int(sys.argv[1]))
