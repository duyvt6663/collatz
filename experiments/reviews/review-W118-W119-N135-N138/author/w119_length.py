def endpoint(w,c):
    M=3**(len(w)+1)
    for g in w:c=((3*c+1)*pow(2**g,-1,M))%M
    return c
def rival(y,t,m):
    if not m:return ()
    if not y%3:return None
    for b in range(3-y%3,t-m+2,2):
        a=rival(((y<<b)-1)//3,t-b,m-1)
        if a is not None:return (b,)+a
def generate(stop):
    valid=set(((c,()) for c in (0,1,2)))
    for k in range(1,stop+1):
        nxt=set()
        n=0
        for c,w in sorted(valid):
            for g in (2,3,4):
                u=w+(g,)
                if (1+u[0]%2,u[1:]) not in valid: continue
                n+=1
                a=rival(endpoint(u,c),sum(u),k+1)
                if a is None:
                    nxt.add((c,u))
        valid=nxt
        print(k,n,len(valid))
        if not valid:break
        yield valid

levels=list(generate(23))
assert len(levels)==22 and len(levels[-1])==9
for c,w in levels[-1]:
    # Append just one odd step, allowing either parity at its image.
    a=w+(1,)
    assert any(rival(endpoint(a[j:],c if j==0 else 1+a[j-1]%2),
                     sum(a[j:]),len(a)-j+1) is not None
               for j in range(len(w)))
