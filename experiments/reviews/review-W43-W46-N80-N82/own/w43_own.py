"""Independent check of W43 (fixed-height arrival count). Own construction and own
W36 / W28 tests; nothing imported from the author's code. Usage: python3 w43_own.py [sign]
sign = +1 (3x+1, default) or -1 (3x-1 mirror)."""
import sys
from math import comb, lgamma, log, log2
SIGN = int(sys.argv[1]) if len(sys.argv) > 1 else 1

def T(v):
    return (3 * v + SIGN) // 2 if v & 1 else v // 2

def prefix_len(h):
    # shortest t with (15/16) 3^(ones in first t letters of 1110 1110 ...) / 2^t > 2^h
    t = 0
    while True:
        ones = sum(1 for i in range(t) if i % 4 != 3)
        if 15 * 3 ** ones > 16 * 2 ** (t + h):
            return t
        t += 1

def good_tails(n, p):
    # DFS over words with p ones, every nonempty prefix having 3^a > 2^i
    out = []
    def rec(w, a):
        i = len(w)
        if i == n:
            if a == p: out.append(w)
            return
        for b in (1, 0):
            a2 = a + b
            if a2 > p or (n - i - 1) < (p - a2): continue
            if 3 ** a2 > 2 ** (i + 1):
                rec(w + [b], a2)
    rec([], 0)
    return out

def lift_affine(word):
    # 2^i T^i(x) = 3^a x + c along the prescribed word; flip bit i if parity is wrong
    x, a, c = 0, 0, 0
    for i, b in enumerate(word):
        val = (3 ** a * x + c) >> i  # floor; exact when x satisfies previous constraints
        if (val & 1) != b:
            x += 1 << i
        if b:
            c = 3 * c + SIGN * (1 << i)
            a += 1
    return x

def w36_input(path, k, z):
    for i in range(1, len(path) - k + 1):
        if min(path[i:i + k]) > z:
            return i - 1, path[i - 1]
    return None

def in_P(path, i, level):
    # W28 membership of path[i] in P_level, using the general "next odd value" wording
    Z = 1 << level
    v = path[i]
    if not (v & 1 and Z // 2 < v < Z): return False
    j = i + 1
    while path[j] % 2 == 0:
        j += 1
        if j >= len(path): return False
    if path[j] <= Z: return False
    return all(w > Z // 2 for w in path[i + 1:i + 1 + level])

def check(k, h):
    t = prefix_len(h)
    front = [1 if i % 4 != 3 else 0 for i in range(t)]
    n = k - t - 4
    p = 0
    while 3 ** p < 2 ** (k + h): p += 1
    if p > n: return (k, h, t, n, p, 'empty')
    B, z = 1 << k, 1 << (k + h)
    tails = good_tails(n, p)
    D, R = set(), set()
    starts = set()
    for tail in tails:
        w = front + tail
        r = lift_affine(w)
        x = r + 15 * (1 << (k - 4))
        assert 15 * B // 16 <= x < B
        path = [x]
        for _ in range(t + k + h + 2 * (k + h) + 5):
            path.append(T(path[-1]))
        assert [v & 1 for v in path[:len(w)]] == w
        assert all(v > B for v in path[1:t + k + h + 1]) and all(v > z for v in path[t:t + k + h + 1])
        i, u = w36_input(path, k, z)
        assert i < t
        assert in_P(path, 0, k)
        arr = next(s for s in range(1, len(path) - (k + h) - 2) if in_P(path, s, k + h))
        assert arr < t
        D.add(u); R.add(path[arr]); starts.add(x)
    m = len(tails)
    assert len(starts) == m and n * m >= comb(n, p)
    return (k, h, t, n, p, -(-comb(n, p) // n), m, len(D), len(R))

if __name__ == '__main__':
    print('sign', SIGN)
    for k, h in [(29, 1), (29, 2), (33, 1), (36, 2), (44, 2), (46, 3), (50, 3)]:
        print(*check(k, h))
