"""Referee brute force: B_r(N) for small N by literal iteration of T over every odd n < 2^N."""
import sys
def runs(n, r):
    S = 0
    for i in range(r):
        while n % 2:
            S += 1
            n = (3 * n + 1) // 2
        if i == r - 1:
            break
        while n % 2 == 0:
            n //= 2
    return S
if __name__ == '__main__':
    Nmax = int(sys.argv[1])
    best = {r: 0 for r in (2, 3, 4, 5)}
    for N in range(1, Nmax + 1):
        for n in range(max(1, 1 << (N - 1)) | 1, 1 << N, 2):
            for r in (2, 3, 4, 5):
                s = runs(n, r)
                if s > best[r]:
                    best[r] = s
        print(N, *(best[r] for r in (2, 3, 4, 5)))
