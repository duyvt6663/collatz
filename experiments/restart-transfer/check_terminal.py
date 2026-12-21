"""Finite tests of final-jump spacing. There is no survival assumption."""
from itertools import combinations


def inspect(u, show=False):
    assert u % 18 == 9
    X = (3*u-1)//2
    x = [X]
    rows = ''
    scale, cost = [27], [27]
    while x[-1] % 2 or x[-1] % 8 == 0:
        assert len(rows) < 500
        odd = x[-1] % 2
        rows += 'A' if odd else 'B'
        scale.append(scale[-1]*(3 if odd else 9))
        cost.append(cost[-1]*(2 if odd else 8))
        x.append((3*x[-1]-1)//2 if odd else 9*x[-1]//8)
    out = []
    for d in range(len(rows)):
        if d and rows[d-2:d] != 'BA':
            continue
        m = scale[d]//27
        hits = []
        cross = None
        B = 12*m*(X-1)
        for j in range(d, len(rows)):
            p, q = scale[j]//m, scale[j+1]//m
            if cost[j] <= B < cost[j+1]:
                cross = j
            if 24*abs((x[j]%p)*q-(x[j+1]%q)*p) >= p*q:
                hits.append(j)
                assert cost[j] <= 21*m*X
        if cross is None or cross+1 >= len(rows) or hits[-1]+1 >= len(rows):
            continue
        t = hits[-1]
        assert cross in hits and t in (cross, cross+1)
        assert 11*m*X < cost[t+1]
        if rows[t+1] == 'B':
            assert 19*m*X < cost[t+1]
        out.append((d,m,cross,t))
    if show:
        print(f'u={u}, rows={rows}, first stop={x[-1]}, readings={out}')
    pairs = adjacent = triples = 0
    for (d,m,c,t), (e,n,b,v) in combinations(out, 2):
        assert n>=27*m and (n>=81*m or e==d+2)
        assert t<b<=v
        assert cost[b] > 21*m*X
        pairs += 1
        adjacent += v==t+1
    for i in range(len(out)-2):
        d,m,c,t = out[i]
        e,n,b,v = out[i+1]
        g,k,_,r = out[i+2]
        if r==t+2:
            assert e==d+2 and g==d+4
            assert rows[d:g]=='BABA' and rows[t:t+4]=='BBBA'
            triples += 1
        if i+3<len(out):
            assert out[i+3][3]>=t+4
    return len(out),pairs,adjacent,triples


def prefixes(depth):
    stack = [(0,13,27,0,1)]
    while stack:
        n,b,p,t,v = stack.pop()
        if n == depth:
            yield 9+18*t
            continue
        for w,a,m in ((2,1,3),(8,0,9)):
            d = ((a-b)*pow(p,-1,w))%w
            y = b+p*d
            z = (3*y-1)//2 if a else 9*y//8
            stack.append((n+1,z,p*m,t+v*d,v*w))


if __name__ == "__main__":
    main = inspect(32663079099,show=True)
    assert main[3]>0
    results = list(map(inspect,prefixes(16)))
    print('Ordinary representatives:',len(results))
    print('Completed readings, ordered pairs, adjacent pairs, adjacent triples:',
          tuple(map(sum,zip(*results))))
