"""Referee: replay each witness start by literal iteration of T (no run formula)."""
import sys, glob, os
def first_runs(n, r):
    S = 0
    for i in range(r):
        while n & 1:
            S += 1
            n = (3 * n + 1) >> 1
        if i == r - 1:
            break
        while not n & 1:
            n >>= 1
    return S
for path in sorted(glob.glob(os.path.join(sys.argv[1], 'wit_*.hex'))):
    _, r, N = os.path.basename(path)[:-4].split('_')
    r, N = int(r), int(N)
    n = int(open(path).read().strip(), 16)
    assert n & 1 and 0 < n < (1 << N), path
    print(r, N, first_runs(n, r))
