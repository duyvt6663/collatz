"""Own backward search (step by step, not group by group) for sources of a first crossing
with a TOTAL pair budget r over the whole history. Independent of W41's recover().
State: value v, run of consecutive values > z (going backward), pairs committed, current even run.
Rules (W36): stop at the first value <= B (success iff B/2 < v < B); a run of k values > z
before u is an earlier qualifying window (reject); multiples of 3 above B are dead ends."""
import sys, time
SIGN = 1
def T(v): return (3*v + SIGN)//2 if v & 1 else v//2

def sources(k, u, z, r, depth_cap=20000):
    B = 1 << k
    assert B < u <= z and u & 1
    w = u
    for _ in range(k):
        w = T(w); assert w > z, 'u is not recorded at z'
    found = set(); nodes = 0
    stack = [(u, 0, 0, 0, 0)]   # v, run, pairs, even_run, depth
    while stack:
        v, run, pairs, ev, dep = stack.pop()
        nodes += 1
        assert dep < depth_cap
        # even predecessor 2v (one more even step in the current run)
        if pairs + (ev + 1)//2 <= r and (2*v) % 3:      # 2v multiple of 3 iff v is: dead anyway
            w = 2*v; rr = run + 1 if w > z else 0
            if rr < k: stack.append((w, rr, pairs, ev + 1, dep + 1))
        # odd predecessor (2v - SIGN)/3 closes the group
        if (2*v - SIGN) % 3 == 0:
            w = (2*v - SIGN)//3
            if w & 1:
                np_ = pairs + ev//2
                if w <= B:
                    if B//2 < w < B: found.add(w)
                    continue
                rr = run + 1 if w > z else 0
                if rr < k and w % 3: stack.append((w, rr, np_, 0, dep + 1))
    return sorted(found), nodes

if __name__ == '__main__':
    k = 29
    if len(sys.argv) > 1 and sys.argv[1] == 'minus':
        SIGN = -1
    cases = [(4306176991842799, 1 << 52, range(0, 6)),
             (331907378359535, 331907378359535, range(0, 3)),
             (289865525019263, 289865525019263, range(0, 6))]
    for u, z, rs in cases:
        for r in rs:
            t0 = time.time()
            s, n = sources(k, u, z, r)
            print('u', u, 'z', z, 'total pair budget', r, '->', s, 'nodes', n, '%.1fs' % (time.time()-t0), flush=True)
