"""Reviewer's independent check of W54's barrier and W56's theorem (and the 3n-1 mirror).

For a reference parity word, realised by the least positive start (and some lifts), compute the
endpoint X after every prefix length n (also inside a triple) and search *all* inverse paths into
X of length m < n for one whose multiplier 3^b/2^m strictly exceeds the reference 3^a/2^n.
Completeness of the pruning: a winner with b > a has a final segment with exactly a odds that is
itself a shorter, stronger path (and it is met earlier in the backward search); a winner with b <= a
needs 2^(n-m) > 3^(a-b) >= 1, hence fewer even steps than the reference.  So we only explore
b <= a and evens < n - a.  Rivals may start at any positive integer and need not pass.
sign=+1 is 3n+1, sign=-1 is the mirror 3n-1 (positive integers only).
"""
import sys, itertools, random

DIG = {'A': '110', 'B': '101'}

def step(x, s):
    return (3*x + s)//2 if x & 1 else x//2

def realise(bits, s, h=0):
    """least positive start with this parity word, plus h*2^len; built by direct bit lifting"""
    n = len(bits); z = 0
    for j in range(n):          # choose bit j of z so that the j-th parity matches
        x = z
        for t in range(j): x = step(x, s)
        if (x & 1) != int(bits[j]): z += 1 << j
        # adding 2^j keeps parities 0..j-1 and flips parity j
    if z == 0: z = 1 << n
    z += h << n
    x = z; a = 0
    for j, bt in enumerate(bits, 1):
        assert (x & 1) == int(bt)
        a += x & 1; x = step(x, s)
    return z

def passes(z, n, s):
    x, a = z, 0
    for j in range(1, n+1):
        a += x & 1; x = step(x, s)
        if 3**a <= 1 << j: return False
    return True

def shortcut(X, n, a, s, record=None, ref=None):
    """inverse DFS; returns (start, m, b) of a strictly stronger shorter path, or None"""
    E = n - a
    stack = [(X, 0, 0)]
    while stack:
        v, m, b = stack.pop()
        if m and m < n and 3**b << n > 3**a << m:
            return (v, m, b)
        if m >= n - 1: continue
        # even predecessor
        if m - b + 1 < E: stack.append((2*v, m+1, b))
        # odd predecessor u with (3u+s)/2 = v
        if b < a and (2*v - s) % 3 == 0:
            u = (2*v - s)//3
            if u > 0 and u & 1: stack.append((u, m+1, b+1))
    return None

def check_word(word, s, lifts=(0, 1), all_prefixes=True):
    bits = ''.join(DIG[c] for c in word)
    bad = []
    for h in lifts:
        z = realise(bits, s, h)
        x, a = z, 0
        for n in range(1, len(bits)+1):
            a += x & 1; x = step(x, s)
            if 3**a <= 1 << n: bad.append(('fails', h, n)); break
            if all_prefixes or n == len(bits):
                r = shortcut(x, n, a, s)
                if r: bad.append(('shortcut', h, n, r)); break
    return bad

def allowed_tails(L):
    for t in itertools.product('AB', repeat=L):
        t = ''.join(t)
        if 'AA' not in t: yield t

if __name__ == '__main__':
    out = []
    for s, name in ((1, '3n+1'), (-1, '3n-1')):
        # W54 barrier: 110^k, start 8^k h - 5 (3n+1) or 8^k h + 5 (3n-1), all prefixes
        tot = viol = 0
        for k in range(1, 13):
            for h in (1, 2, 3, 7):
                z = 8**k*h - 5*s
                bits = '110'*k
                x, a = z, 0
                for n in range(1, 3*k+1):
                    assert (x & 1) == int(bits[n-1])
                    a += x & 1; x = step(x, s)
                    tot += 1
                    if shortcut(x, n, a, s): viol += 1
                assert x == 9**k*h - 5*s
        print(name, 'W54 barrier 110^k, k<=12, h in 1,2,3,7, all prefixes:', tot, 'prefixes,', viol, 'shortcuts', flush=True)
        # W56 rule: AAAB + every no-AA tail up to 10 letters (all prefixes, 2 lifts)
        cnt = viol = 0; ex = None
        for L in range(0, 11):
            for t in allowed_tails(L):
                w = 'AAAB' + t
                b = check_word(w, s, lifts=(0, 1), all_prefixes=(L == 10 or L < 4))
                cnt += 1
                if b: viol += 1; ex = ex or (w, b)
        print(name, 'W56 rule AAAB+no-AA tails, total length 4..14 letters:', cnt, 'words,', viol, 'with a failure/shortcut', ex, flush=True)
        # random longer allowed words (to 24 letters = 72 steps), endpoint only, 3 lifts
        random.seed(1)
        viol = 0
        for _ in range(60):
            t = 'B'
            while len(t) < 20:
                t += 'B' if t[-1] == 'A' else random.choice('AB')
            w = 'AAA' + t
            if check_word(w, s, lifts=(0, 1, 5), all_prefixes=False): viol += 1
        print(name, 'W56 rule, 60 random allowed words of 23 letters, 3 lifts each:', viol, 'with a shortcut', flush=True)
        # controls: one adjacent AA after the first B, or an opening other than AAAB
        res = {}
        for w in ('AAAB' + 'AA' + 'B'*6, 'AAAB' + 'B'*3 + 'AA' + 'B'*3, 'AAAAB' + 'B'*8, 'AAB' + 'B'*9,
                  'AAAA' + 'B'*9 + 'AABB', 'AAAB' + 'BAB'*3 + 'AAB'):
            b = check_word(w, s, lifts=(0,), all_prefixes=True)
            res[w] = b[0] if b else None
        for w, r in res.items(): print(name, 'control', w, '->', r, flush=True)
