"""Exact counts at every depth in five moving intervals.

Stop a singleton after 256 rows if still legal. A cap hit fails this
finite check, so an incomplete run cannot report a first empty depth.
"""
from collections import Counter


def next_state(x):
    if x % 2:
        return (3*x-1)//2
    if x % 8 == 0:
        return 9*x//8
    return None


def scan(j):
    k, high = 2**(5*j), 2**(8*j)
    t = (k+9)//18
    start = 9+18*t
    r = (high-start)//18+1
    assert start-18 <= k < start <= high < start+18*r
    hits = Counter()
    # Remove the compulsory first A before using odd strides.
    hits[0] = r
    stack = [(next_state(start), 27, r, 1)]
    while stack:
        x, s, size, n = stack.pop()
        if not size:
            continue
        assert n < 256
        if size == 1:
            while x is not None:
                assert n < 256
                hits[n] += 1
                n += 1
                x = next_state(x)
            continue
        hits[n] += size
        a = (x+1) % 2
        b = -x*s % 8
        stack.append(((3*(x+s*a)-1)//2, 3*s, (size+1-a)//2, n+1))
        stack.append((9*(x+s*b)//8, 9*s, (size+7-b)//8, n+1))
    if j <= 3:
        direct = Counter()
        for x in range(start, high+1, 18):
            for i in range(256):
                if x is None:
                    break
                direct[i] += 1
                x = next_state(x)
            else:
                raise AssertionError("direct test exhausted the row budget")
        assert hits == direct
    d = r.bit_length()-1
    assert hits[d-1] >= d+2
    assert all(hits[i] >= hits[i+1] for i in range(max(hits)+1))
    return (j, r, d, hits[d-1], hits[d+2], hits[max(hits)], max(hits)+1)


if __name__ == "__main__":
    print("j, initial count, d, count at d-1, count at d+2, final count, first empty")
    for j in range(1, 6):
        print(*scan(j))
