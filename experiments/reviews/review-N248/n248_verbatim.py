from fractions import Fraction

def generate(r):
    H = r*r+r
    S = [0]
    for i in range(1,H+1):
        s = S[-1]
        S.append(s + (3**s < 1<<i))
    h = next(j for j in range(r*r,H)
             if (r+1)<<j <= r*3**S[j] <= (r+5)<<j)
    bits = [S[j+1]-S[j] for j in range(h)]*2
    x = v = (8*h) << (2*h)
    w = 1
    for j,b in enumerate(bits):
        if v%2 != b:
            x += 1<<j
            v += w
        v = (3*v+1)//2 if b else v//2
        w *= 3**b
    y = [x]
    for b in bits:
        t = y[-1]
        assert t%2 == b
        y.append((3*t+1)//2 if b else t//2)
    assert min(y[1:])>x and len(set(y)) == 2*h+1
    return list(zip(y[:h],y[h:2*h]))

def best(points):
    peak = 1
    for u,v in points:
        events = []
        for t,z in points:
            if u==t: continue
            a,b = Fraction(z-v,t-u),Fraction(z-v+1,t-u)
            if a>b: a,b = b,a
            events += [(a,-1),(b,1)]
        hits = 1
        for _,kind in sorted(events):
            hits -= kind
            peak = max(peak,hits)
    return peak

for r in (8,11,19):
    points = generate(r)
    k = best(points)
    print(r,len(points),k,(len(points)+k-1)//k,flush=True)
