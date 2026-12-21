"""Check sharpness of the weighted two-sided pigeonhole bound."""
from collections import deque
from functools import lru_cache
from math import gcd


@lru_cache(None)
def stops(q, n):
    if n <= 0:
        return ('',)
    return (tuple('A'+w for w in stops(q, n-1))
            + tuple('B'+w for w in stops(q, n-q-1)))


def act(x, rows, M):
    for a in rows:
        w, f = (2, 3) if a == 'A' else (8, 9)
        x = (f*x-(a == 'A'))*pow(w, -1, M) % M
    return x


def inverse(x, rows, M, widen=False):
    for a in rows[::-1]:
        w, f = (2, 3) if a == 'A' else (8, 9)
        if widen:
            M *= w
        x = (w*x + (a == 'A'))*pow(f, -1, M) % M
    return x, M


@lru_cache(None)
def connectors(M, x):
    """Positive row words connecting one residue to every other modulo M."""
    paths = {x: ''}
    work = deque([x])
    while work:
        a = work.popleft()
        for letter in 'AB':
            b = act(a, letter, M)
            if b not in paths:
                paths[b] = paths[a]+letter
                work.append(b)
    assert len(paths) == M
    return paths


def realize(rows, M):
    # X=13 mod 27, X=0 mod M, prescribed rows, and stop at 2 mod 8.
    r, W = inverse(2, rows, 8, widen=True)
    k = (r-13)*pow(27, -1, W) % W
    k += W*((-13-27*k)*pow(27*W, -1, M) % M)
    u = 9+18*k
    X = (3*u-1)//2
    assert u % 18 == 9 and X % 27 == 13 and X % M == 0
    return u, X


def read(x, rows, K):
    residues = [x % K]
    for a in rows:
        w, f = (2, 3) if a == 'A' else (8, 9)
        assert x % w == (a == 'A')
        x = (f*x-(a == 'A'))//w
        residues.append(x % K)
    assert x % 8 == 2
    return residues


def cut(rows, i, q, n, step):
    word = ''
    while n > 0:
        word += rows[i]
        n -= 1 if rows[i] == 'A' else q+1
        i += step
    return word


def saturate(h, e, M):
    assert gcd(M, 6) == 1
    K = M*2**h*3**e
    bound = M*len(stops(2, h))*len(stops(1, e))
    # Control every cut pair and residue on a single finite orbit.
    rows = 'A'*e
    now = act(0, rows, M)
    sites = []
    for past in stops(1, e):
        pre = past[::-1]
        for future in stops(2, h):
            for target in range(M):
                entry, _ = inverse(target, pre, M)
                rows += connectors(M, now)[entry] + pre
                sites.append(len(rows))
                rows += future
                now = act(target, future, M)
    rows += 'A'*(h+1)
    u, X = realize(rows, M)
    states = read(X, rows, K)
    assert len(set(states[i] for i in sites)) == len(sites) == bound
    # Compare the full residue with the past/future and quotient tag
    # on all sites, including sites not prescribed in the construction.
    by_state, by_word = {}, {}
    for i in range(e, len(rows)-h+1):
        tag = (cut(rows, i-1, 1, e, -1), cut(rows, i, 2, h, 1),
               states[i]//(2**h*3**e))
        assert by_state.setdefault(states[i], tag) == tag
        assert by_word.setdefault(tag, states[i]) == states[i]
    assert len(by_state) == len(by_word) == bound
    return len(rows), bound, len(rows)-h-e+1, u.bit_length()


if __name__ == '__main__':
    assert __debug__
    cases = [(h, e, M) for h in range(5) for e in range(5) for M in (1, 5, 7)]
    cases.extend([(5, 4, 11), (3, 3, 25)])
    tests = [saturate(*case) for case in cases]
    print('Cases', len(tests), 'prescribed sites', sum(t[1] for t in tests),
          'all eligible sites', sum(t[2] for t in tests))
    print('Largest (rows, prescribed sites, eligible sites, bits)',
          max(tests))
