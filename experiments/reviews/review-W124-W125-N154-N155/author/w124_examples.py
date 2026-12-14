def T(x):
    return (3*x+1)//2 if x%2 else x//2

def inverse(states):
    return {**{2*y:v for y,v in states.items()},
            **{(2*y-1)//3:v+1 for y,v in states.items() if y%3==2}}

def trace(w,n,e):
    xs=[w]
    for _ in range(n):xs.append(T(xs[-1]))
    v=next(y for y in inverse({xs[e]:0}) if y!=xs[e-1])
    rivals={v:v%2}
    a=0
    out=[]
    for t in range(e-1,-1,-1):
        a+=xs[t]%2
        m=max(rivals.values())
        assert xs[t] not in rivals
        if out:
            before=out[-1]
            assert 0<=m-before[2]<=1
            if a-m>before[3]:
                assert xs[t]%2 and m==before[2] and rivals[2*before[4]]==m
        y=min(y for y in rivals if rivals[y]==m)
        out.append((t,a,m,a-m,y))
        rivals=inverse(rivals)
    return v,list(reversed(out))

if __name__=='__main__':
    for w,n,e in [(325791,21,21),(462751,22,10),(462751,22,22)]:
        v,r=trace(w,n,e)
        print(w,e,v,'deficits', [row[3] for row in r], 'crossings',
              [row for row,s in zip(r,r[1:]) if row[3]>s[3]])


def times(w,e,extra):
    xs=[w]
    for _ in range(e):xs.append(T(xs[-1]))
    v=next(y for y in inverse({xs[e]:0}) if y!=xs[e-1])
    rivals={v:v%2}
    out={i:[] for i in range(e) if xs[i]%2}
    for d in range(1,e+extra+1):
        counts=set(rivals.values())
        for i in out:
            if sum(x%2 for x in xs[i:e]) in counts:
                out[i].append(d-e+i)
        if d<e+extra:rivals=inverse(rivals)
    return {i:(min(hs) if hs else None) for i,hs in out.items()}

if __name__=='__main__':
    for w,e in [(325791,21),(462751,10),(462751,22)]:print(w,e,times(w,e,14))
    assert times(325791,21,14)[0]==4
    assert times(462751,10,14)[0]==4
    assert times(462751,22,14)[0]==9
    _,values=trace(325791,21,21)
    assert values[6]==(6,13,13,0,1236990)
    assert values[7][3]==-1 and values[0][3]==3
