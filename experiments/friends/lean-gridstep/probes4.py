"""Exact sensitivity checks. No output is used as a Lean hypothesis."""
from functools import lru_cache
from itertools import product

from whole import CUT, M, ROWS, lo, run


def run_deletion(row, level, n, pairs, interrupted):
    """Enumerate only words that could still violate N64 (or N64 or N65).

    The two most recent positive locations suffice. Once a violation
    has occurred both indices are discarded. Targets stay fixed.
    """
    p, q = ROWS[row]
    span = 35 if row == 'A' else 38
    scale, tip = 576, 360
    phi = [0]
    for h in range(1, CUT+n+1):
        inc = (scale*14//100 if h == 1 else scale*20//100 if h == 2
               else scale*(2**h-1)//(2*2**h))
        phi.append(min(8*scale, phi[-1]+inc))
    saved = 0
    for z, w, t, _ in pairs:
        width = level*2**60*M*(w-z+3)*69315 // (lo(q, w)*100000*q)
        f = [(z+j*p)//q for j in range(n+1)]
        fee = [[scale*lo(q, (z+j*p) % q+w-z)*(2**h-1)//(M*2**h)
                for h in range(CUT+n)] for j in range(n+1)]

        @lru_cache(None)
        def walk(j, h, mark, b, last, prev):
            if b <= 0:
                return 0
            if last is not None:
                if h:
                    last, prev = j, last
                if j-last >= span or (interrupted and j-prev >= span+3):
                    last = prev = None
                elif n-last < span and (not interrupted or n-prev < span+3):
                    return 0
            if j == n:
                m = (width+1)*2**h // 2**(f[-1]+1)+1
                return b*(m-m//3)
            total = 0
            for H in range(h+f[j+1]-f[j]):
                a = h+f[j+1]-f[j]-H
                if (h <= 1 or mark) and a >= 3:
                    continue
                if (h, a) in ((3, 5), (5, 7)):
                    continue
                nxt = ((h == 0 or mark) and a == 1) or (
                    H == 1 and (h, a) in ((2, 3), (4, 5)))
                extra = tip if (j == 0 and a >= 3) or (j == n-1 and a <= 2) else 0
                cost = fee[j+1][H]+phi[h]-phi[H]+extra
                total += walk(j+1, H, nxt, b-cost, last, prev)
            return total

        saved += sum(walk(0, h, False, t+tip-fee[0][h], -1, -1) for h in range(CUT))
        walk.cache_clear()
    print(row, 'N64+65' if interrupted else 'N64', 'debit reduction', saved, flush=True)


def shorter(w, saving=1):
    """Try smaller total divisions at the same odd depth and endpoint."""
    b = s = 0
    for a in w:
        b, s = 3*b+2**s, s+a
    mod = 3**len(w)
    y = b*pow(2, -s, mod) % mod

    def visit(v, left, room):
        if not left:
            return True
        if v % 3 == 0:
            return False
        for a in range(3-v % 3, room-left+2, 2):
            if visit((v*2**a-1)//3, left-1, room-a):
                return True
        return False
    return visit(y, len(w), s-saving)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for row, level, n in [('A', 2075, 41), ('B', 25529, 44)]:
        pairs, _, _ = run(row, level, n, 576, 360)
        for interrupted in (False, True):
            run_deletion(row, level, n, pairs, interrupted)
        for j in range(40 if row == 'A' else 41, 46):
            print('length', j)
            run(row, level, j, 256, 160)
        for probe in ['old', 'sixteenth', 'four', 'all', 'potential', 'no_credit',
                      'destinations', 'binary', 'density']:
            print('probe', probe)
            run(row, level, n, 256, 0 if probe == 'no_credit' else 160, probe)
    for row, level, n in [('A', 2158, 41), ('B', 25528, 44)]:
        run(row, level, n, 576, 360)
    for row, level, n in [('A', 2159, 41), ('B', 25529, 44)]:
        run(row, level, n, 640, 400)
    for split in (None, 0, 1, 2):
        run('A', 2162, 41, 128, 80, 'old', split)
    for k in range(1, 17):
        hits = [w for w in product((1, 2), repeat=k) if shorter(w)]
        print('shorter', k, [''.join(map(str, w)) for w in hits])
        for w in hits:
            assert k == 16 and not shorter(w, 2)
            assert sum(w[:15]) >= 25
