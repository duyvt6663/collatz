"""Check finite signed models, forced jumps and transfer with integer arithmetic."""
from itertools import product

assert __debug__


def read(word):
    base, scale, width = 13, 27, 1
    V, P, digits, hits = [width], [scale], [], []
    for row in word:
        w, f, bit = (2, 3, 1) if row == 'A' else (8, 9, 0)
        h = next(h for h in range(w) if (base + scale*h) % w == bit)
        b, rem = divmod(f*(base+scale*h)-bit, w)
        assert rem == 0 and 2 <= b < scale*f
        digits.append(h)
        width *= w
        scale *= f
        hits.append(24*abs(b-f*base) >= scale)
        base = b
        V.append(width)
        P.append(scale)
    assert hits[0]
    return V, P, digits, hits


def model(word, data):
    V, P, digits, hits = data
    n = len(word)
    k = n - hits[::-1].index(True)
    # One model covers every later cutoff through n.
    centers = {(7 if word[j] == 'A' else 1)*digits[j] for j in range(k, n)}
    assert len(centers) <= 1
    c = next(iter(centers), 0)
    z = 91 + 27*(7*sum(V[i]*digits[i] for i in range(k))-c*V[k])
    states = [z]
    assert z % 27 == 10 and abs(z)+7 <= 189*V[k]
    for i, row in enumerate(word):
        w, f, bit = (2, 3, 1) if row == 'A' else (8, 9, 0)
        y, rem = divmod(f*z-7*bit, w)
        assert rem == 0 and y*z > 0 and abs(y) > abs(z)
        assert V[i+1]*(abs(y)+7) <= 7*P[i+1]*V[k]
        z = y
        states.append(z)
    return states, k, c


def check(word, counts, centers):
    data = read(word)
    V, P, _, hits = data
    states, k, center = model(word, data)
    if k < len(word):
        centers.add(center)
    for b in range(1, len(word)):
        for a in range(b):
            L = 0
            while b+L < len(word) and word[a+L] == word[b+L]:
                L += 1
            # The maximal match gives the strongest upper bound.
            n = b+L
            diff = abs(states[b]-states[a])
            assert diff > 0 and diff % (V[n]//V[b]) == 0
            counts[0] += 1
            for cutoff in range(1, n):
                if V[n] < 7*P[b]*V[cutoff]:
                    break
                assert any(hits[cutoff:n])
                counts[1] += 1


def transfer(prefix, suffix, X):
    # Use a hypothetical X to set the cutoff, without assuming the
    # concatenation is realizable from X. A true realization is impossible.
    assert prefix.endswith("BA")
    d, n = len(prefix), len(suffix)
    V, P, _, hits = read(prefix+suffix)
    v, p, _, jump = read(suffix)
    m = P[d]//27
    crossing = next(t for t in range(d, d+n) if 27*V[t+1] > 12*m*(X-1))
    k = crossing+2-d
    assert k < n and 27*V[d+k] > 21*m*X
    b = next(i for i in range(1, n) if suffix[i:] == suffix[:-i])
    assert v[n] >= 7*p[b]*v[k]
    j = next(i for i in range(k, n) if jump[i])
    assert 27*V[d+j] > 21*m*X
    starts = [i for i in range(2, d+k) if V[d+k] >= 2*V[i]*m]
    assert starts
    assert any(hits[max(starts):d+j+1])
    # Row-only criterion for the original reading at offsets d,d+b.
    end = next(t for t in range(d+b+1, d+n+1) if 2**t >= 5376*X*3**(d+b))
    first = next(i for i in range(end) if 27*V[i+1] > 12*(X-1))
    assert any(hits[first+2:end])


if __name__ == '__main__':
    counts, centers = [0, 0], set()
    for letters in product('AB', repeat=12):
        check(''.join(letters), counts, centers)
    for period in ('A', 'B', 'BA', 'ABBA', 'ABAAA', 'BBABA'):
        check(period*10, counts, centers)
    assert counts[1] and centers == set(range(8))
    print("Repeat tests", counts[0], "cutoffs forcing a jump", counts[1],
          "quiet centers", sorted(centers))
    cases = 0
    for d in range(2, 8):
        for pre in product('AB', repeat=d-2):
            for period in ('A', 'B', 'BA', 'AAB', 'BBABA'):
                transfer(''.join(pre)+'BA', period*60, 13+27*251)
                cases += 1
    print("Beyond-window jumps transferred on symbolic paths", cases)
