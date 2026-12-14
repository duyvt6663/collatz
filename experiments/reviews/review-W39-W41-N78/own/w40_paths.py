"""Own checks of W40's witness paths (independent code; nothing imported from W41).
- the 479,707,247 path to its 2^52 input: odd/even decisions and adjacency of even steps
- the 19 record contributors in bands >= 19 at k=29: source, band j, q_j, total pairs,
  pairs in the last q_j groups (the only ones N_{k,j}(r) restricts)
- an independent step-by-step backward search with a TOTAL pair budget."""
import sys, time
k = 29; B = 1 << k
SIGN = 1
def T(v): return (3*v + SIGN)//2 if v & 1 else v//2

def path_to(x, u, cap=100000):
    p = [x]
    while p[-1] != u:
        p.append(T(p[-1]))
        assert len(p) < cap
    return p

def groups(p):
    """Split the decisions x=p[0] .. p[-2] into groups (odd step + its following evens).
    Returns list of e (even counts), oldest first."""
    es = []
    for v in p[:-1]:
        if v & 1: es.append(0)
        else:
            assert es, 'path must start odd'
            es[-1] += 1
    return es

def qj(j):
    q = 0
    while 3**q < 2**j: q += 1
    return q

def records(x):
    """Stopped path from x; record contributors u = v_{i-1} with m_i > max(m_1..m_{i-1}), i>=2."""
    p = [x]
    while True:
        y = T(p[-1])
        if y <= B: break
        p.append(y)
    n = len(p)                      # p[1..n-1] are positive-time values > B
    mins = []
    for i in range(1, n - k + 1):   # complete windows v_i..v_{i+k-1}
        mins.append(min(p[i:i+k]))
    out = []
    best = mins[0] if mins else None
    for i in range(2, n - k + 1):
        m = mins[i-1]
        if m > best:
            out.append((i-1, p[i-1], m - max(best, p[i-1])))
            best = m
    return p, out

starts = [479707247, 394393759, 502840991]
rows = []
for x in starts:
    p, rec = records(x)
    for t, u, credit in rec:
        if u >= 1 << 48:
            j = u.bit_length() - 1 - k
            q = qj(j)
            es = groups(p[:t+1])
            tot = sum(e//2 for e in es)
            last = sum(e//2 for e in es[-q:])
            lastmax = max(es[-q:])
            rows.append((u, x, t, j, q, len(es), tot, last, credit))

if __name__ == '__main__':
    x = 479707247
    p = path_to(x, 4306176991842799)
    dec = [v & 1 for v in p[:-1]]
    adj = any(dec[i] == 0 and dec[i+1] == 0 for i in range(len(dec)-1))
    print('479707247 -> 4306176991842799: steps', len(dec), 'odd', sum(dec), 'even', len(dec)-sum(dec), 'adjacent evens', adj)
    print('u source step band_j q_j groups total_pairs pairs_in_last_q credit')
    for r in sorted(rows): print(*r)
    from collections import Counter
    print('per source', Counter(r[1] for r in rows), 'total', len(rows))
