"""Independent switch counts (top-down greedy restart count over exact winner sets).
W102: block lists realized by 2-adic lifting of the forward parity word (not W102's 3-adic make).
W103: X=8034710, depth 33.  W104: the smallest six-block seed, depth 81.  Mirror cycles."""
import sys, time
from tree import T, exact_winners, switches

def seed_for(word):
    """smallest positive seed whose first len(word) shortcut parities are word (2-adic lifting)."""
    s = 0
    for j in range(len(word)):
        x = s
        for i in range(j):
            x = T(x)
        if x % 2 != word[j]:
            s += 1 << j
    return s or 1 << len(word)

def block_word(lengths):     # forward order
    w = []
    for L in lengths:
        w += [1]*(L+1) + [0, 1, 0, 0]
    return w

def endpoint(seed, n, sign=1):
    for _ in range(n):
        seed = T(seed, sign)
    return seed

def bits(C):  # forward date order
    N = len(C) - 1
    return ''.join(str(C[d] - C[d-1]) for d in range(N, 0, -1))

def main():
    t0 = time.time()
    for lengths in [(12,), (8, 12), (15, 8), (11, 9, 13), (8, 8, 8, 8), (9, 20, 8)]:
        w = block_word(lengths); n = len(w)
        s = seed_for(w)
        assert [ (endpoint(s, j) & 1) for j in range(n)] == w
        X = endpoint(s, n)
        C, M, width = exact_winners(X, n)
        k, where = switches(M)
        assert M[n] == {s}
        expect = ''.join('1'*L + '01001' for L in lengths[:-1]) + '1'*lengths[-1] + '10001'
        print(lengths, "depth", n, "switches", k, "(2q-1 =", 2*len(lengths)-1, ")",
              "bits ok" if bits(C) == expect else "BITS DIFFER " + bits(C), "max layer", width)
        assert k == 2*len(lengths) - 1 and bits(C) == expect
    print("W102 lists done %.1fs" % (time.time() - t0)); sys.stdout.flush()

    C, M, width = exact_winners(8034710, 33)
    print("W103 X=8034710 depth 33: switches", switches(M)[0], "C33 =", C[33])

    seed = 886236482089156874751
    lens = [8, 9, 10, 8, 8, 8]
    w = block_word(lens)
    assert [(endpoint(seed, j) & 1) for j in range(len(w))] == w
    X = endpoint(seed, 81)
    assert X == 419526136361359733671110011
    t0 = time.time()
    C, M, width = exact_winners(X, 81)
    k, where = switches(M)
    print("W104 smallest seed: depth 81, unique full-depth winner:", M[81] == {seed}, "switches", k,
          "max pruned layer", width, "%.1fs" % (time.time() - t0))
    print("   bits", bits(C))

    # mirror (3n-1) cycles: endpoint on the cycle, depth = whole laps
    for X, lap in ((5, 3), (17, 11)):
        for laps in (3, 5):
            N = lap*laps
            C, M, width = exact_winners(X, N, sign=-1)
            k, where = switches(M, sign=-1)
            print("mirror cycle through", X, "laps", laps, "depth", N, "switches", k, "at depths", where)
            print("   bits", bits(C))


if __name__ == "__main__":
    main()
