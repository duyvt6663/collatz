"""Exact check of the jump band on legal finite integer prefixes."""
from collections import Counter
from itertools import product


def realize(word):
    # A node represents b + P*k. Append the forced low digit of k.
    b, P, k, W = 13, 27, 0, 1
    for a in word:
        w = 2 if a == 'A' else 8
        z = next(d for d in range(w) if (b + P*d) % w == (a == 'A'))
        k += W*z
        W *= w
        b = b + P*z
        b, P = ((3*b-1)//2, 3*P) if a == 'A' else (9*(b//8), 9*P)
    return 9 + 18*k, b


def check(word, counts, starts, offsets):
    u, endpoint = realize(word)
    X = (3*u-1)//2
    x, W, P = [X], [1], [27]
    for a in word:
        odd = a == 'A'
        assert x[-1] % (2 if odd else 8) == odd
        x.append((3*x[-1]-1)//2 if odd else 9*x[-1]//8)
        W.append(W[-1]*(2 if odd else 8))
        P.append(P[-1]*(3 if odd else 9))
    assert x[-1] == endpoint
    # Include a bounded number of further steps only when they are legal.
    for _ in range(20):
        odd = x[-1] % 2 == 1
        if not odd and x[-1] % 8:
            break
        word += 'A' if odd else 'B'
        x.append((3*x[-1]-1)//2 if odd else 9*x[-1]//8)
        W.append(W[-1]*(2 if odd else 8))
        P.append(P[-1]*(3 if odd else 9))
    for d in [0] + [i for i in range(2, len(word)) if word[i-2:i] == 'BA']:
        assert x[d] % 27 == 13
        m = P[d]//27
        # Test the sharper window at every available physical edge,
        # independently of the fit and jump hypotheses.
        candidates = [t for t in range(d, len(word))
                      if 12*(X-1)*m < 27*W[t+1] and 27*W[t] <= 21*X*m]
        assert len(candidates) <= 2
        if len(candidates) == 2:
            assert candidates[1] == candidates[0] + 1
        counts[len(candidates)] += 1
        # At physical age t, the restart scale is P[t]/m. Compute the
        # normalized base from the actual state by taking its remainder.
        Q = [v//m for v in P[d:]]
        B = [v % q for v, q in zip(x[d:], Q)]
        big = [24*abs(B[i+1]*Q[i] - B[i]*Q[i+1]) >= Q[i]*Q[i+1]
               for i in range(len(B)-1)]
        # At the first crossing the preceding edge must jump. Only
        # the crossing edge itself can also jump later on the prefix.
        crossing = next((t for t in range(d+1, len(word)+1)
                         if 27*W[t] > 12*(X-1)*m), None)
        if crossing is not None:
            assert big[crossing-1-d]
            assert not any(big[crossing+1-d:])
            counts['crossing'] += 1
            if crossing < len(word):
                counts['last at second' if big[crossing-d] else 'last at first'] += 1
        for j in range(len(big)-1):
            t = d+j
            if x[t] >= Q[j]:
                continue
            counts['fit'] += 1
            if big[j] and not big[j+1]:
                assert 3*(X-1)*m < 54*W[t] <= 42*X*m
                assert 12*(X-1)*m < 27*W[t+1] and 27*W[t] <= 21*X*m
                assert t in candidates
                counts['positive' if d else 'original'] += 1
                counts[word[t:t+2]] += 1
                starts.add(u)
                offsets.add(d)


if __name__ == '__main__':
    assert __debug__
    counts, starts, offsets = Counter(), set(), set()
    for letters in product('AB', repeat=16):
        check(''.join(letters), counts, starts, offsets)
    assert counts['positive'] and all(counts[w] for w in ('AA', 'AB', 'BA', 'BB'))
    print("Crossings", counts['crossing'], "both dates visible",
          {k: counts[k] for k in ('last at first', 'last at second')})
    assert counts['last at first'] and counts['last at second']
    print("Legal prefixes", 2**16, "eligible windows", counts['fit'])
    print("Band tests at d=0", counts['original'], "at d>0", counts['positive'],
          "distinct starts", len(starts), "offsets", sorted(offsets))
    print("Adjacent rows", {w: counts[w] for w in ('AA', 'AB', 'BA', 'BB')})
    print("Candidate counts per reading", {k: counts[k] for k in range(3)})
