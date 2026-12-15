def step(x):
    return (3*x+1)//2 if x%2 else x//2

def trace(x,n):
    values=[x]
    for _ in range(n):
        values.append(step(values[-1]))
    return values

def first_dates(Y,n):
    # The cutoff itself is implicit at time zero.
    seen={}
    layer=range(1,Y+1)
    for i in range(1,n+1):
        layer={z for u in layer if (z:=step(u))>Y and z not in seen}
        seen.update(dict.fromkeys(layer,i))
    return seen

def previous():
    for x,n,u,s in [(1126015,67,1042431,13),(1394431,210,1278879,7),
                    (1689023,66,1563647,12),(2091647,151,1841895,5)]:
        z=trace(x,n)[-1]
        k=s-1
        assert (4*z+1)%3**k==0
        A=(4*z+1)//3**k*2**k-1
        assert (A-1)//2==u and trace(u,s)[-1]==z
        assert 3*(A+1)>4*(x+1) and A+1<=2*(x+1)
        print(x,z,A,s)
def starts(Y,p,k):
    m=1
    while 10*3**(m+p)<21*2**(m+2*p):
        m+=1
    if 5*3**(m+p)>14*2**(m+2*p):
        p+=1
    word='1'*m+'10'*p+'1'*k+'00'
    n=len(word)
    v=0
    for i,digit in enumerate(word):
        if trace(v,i)[-1]%2!=int(digit):
            v+=1<<i
    for x in range(v,Y+1,1<<n):
        path=trace(x,n)
        A=path[-k-3]
        Q=(A-1)//2
        if 95*(Y+1)<=100*(Q+1)<=103*(Y+1):
            yield p,m,k,x,Q,path

def jumps(Y):
    dates=first_dates(Y,32)
    low=high=0
    out=[]
    for p0 in range(1,7):
        for k0 in range(4,9):
            for p,m,k,x,Q,path in starts(Y,p0,k0):
                E,H,Z=path[-3:]
                assert (Q%3**p)==0 and x<min(Q,Y+1)
                assert min(path[1:])>max(Y,Q) and len(set(path))==len(path)
                assert trace(Q,k+1)[-1]==Z
                assert 2**(dates[H]-k-2)>=3**p
                if Y>=Q:
                    low+=1
                    assert dates[Z]==k+1
                else:
                    high+=1
                    assert 2**(dates[Z]-k-2)>=3**p
                out.append((p,k,x,Q,Z))
    print(Y,low,high)
    if out:
        p,k,x,Q,Z=max(out)
        before=first_dates(Q-1,32)[Z]
        after=first_dates(Q,32)[Z]
        assert 2**(before-k-2)>=3**p and after==k+1
        print((p,k,x,Q,Z),before,after)

if __name__=='__main__':
    previous()
    for Y in (65536,100000,262144):
        jumps(Y)
