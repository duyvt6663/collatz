"""Find the smallest seed starting seven W102 blocks, with the author's census (imported unchanged),
then re-verify it by direct iteration written here."""
import sys, time
sys.path.insert(0, sys.argv[1])
from seeds import census
def T(x): return (3*x+1)//2 if x & 1 else x//2
def nblocks(x):
    q = 0
    while True:
        p = 0
        while x & 1: x = T(x); p += 1
        if p < 9: return q
        for b in (0, 1, 0, 0):
            if x & 1 != b: return q
            x = T(x)
        q += 1
for e in map(int, sys.argv[2:]):
    t = time.time()
    counts, records = census(2**e)
    row = {q: counts[q] for q in sorted(counts) if q >= 5}
    print("2^%d" % e, row, "%.0fs" % (time.time() - t))
    if 7 in records:
        s = records[7][0]
        print("  smallest 7-block seed", s, "~2^%.2f" % (s.bit_length() - 1 + (s / 2**(s.bit_length()-1) - 1)), "blocks by direct iteration:", nblocks(s), "lengths", records[7][1])
        break
    sys.stdout.flush()
