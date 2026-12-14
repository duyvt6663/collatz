"""Exact lists of low runs interrupted once, indexed by position of the high."""



def step(x,sign):
    y=3*x+sign
    return y//(y&-y)


def forward(B,C,n,sign=1):
    """Propagate affine forms in the first state. Include the high only internally."""
    assert 5<=B<=C and n>=3
    def extend(forms,j,lo,hi):
        u,v,w=forms[-1]
        residue=(w-v)*pow(u,-1,2*w)%(2*w)
        x=lo+(residue-lo)%(2*w)
        if x>hi:
            return
        k=len(forms)
        if k==n:
            if j:
                yield j,x,(u*x+v)//w,2*w,2*u,1+(hi-x)//(2*w)
            return
        branches=[(2,True)] if not j and k<n-1 else []
        if j or k<n-1:
            branches.extend((power,False) for power in ((4,8) if j==k-1 and j else (2,4)))
        for power,high in branches:
            a,b,d=3*u,3*v+sign*w,power*w
            L=max(lo,-((b-(2 if high else 1)*B*d)//a))
            H=min(hi,(((3 if high else 2)*C)*d-b-1)//a)
            # Strict affine inequality s*x < t.
            def restrict(s,t):
                nonlocal L,H
                if s>0:H=min(H,(t-1)//s)
                elif s<0:L=max(L,t//s+1)
                elif t<=0:H=L-1
            for i,(p,r,q) in enumerate(forms):
                if high: # earlier low plus one is strictly below high
                    restrict(p*d-a*q,b*q-r*d-d*q)
                elif i==j and j:
                    restrict(a*q-p*d,r*d-b*q-d*q)
                else:
                    restrict(a*q-2*p*d,2*r*d-b*q)
                    restrict(p*d-2*a*q,2*b*q-r*d)
                if L>H:break
            if L<=H:
                yield from extend(forms+[(a,b,d)],k if high else j,L,H)
    yield from extend([(1,0,1)],0,B,2*C-1)


def words(B,n):
    # Every subword of the rescaled path has one of two possible sums.
    bounds=[0]
    for k in range(1,n):
        a=(3**k).bit_length()-1
        assert (3*B-1)**k > (B**k<<a)
        assert (3*B+1)**k < (B**k<<(a+1))
        bounds.append(a)
    def extend(s):
        k=len(s)
        if k==n:
            yield [v-u for u,v in zip(s,s[1:])]
            return
        for t in (bounds[k],bounds[k]+1):
            if all(t-u in (bounds[k-i],bounds[k-i]+1) for i,u in enumerate(s)):
                yield from extend(s+[t])
    yield from extend([0])


def normalized(B,C,n,sign=1):
    """Halve the high to generate words, then center actual forms on that high."""
    for base in words(B,n):
        for j in range(1,n-1):
            if base[j-1]!=2:
                continue
            word=base[:]
            word[j-1]-=1
            word[j]+=1
            left=[]
            a,b,d=1,0,1
            for power in reversed(word[:j]):
                a,b,d=a<<power,(b<<power)-sign*d,3*d
                left.append((a,b,d))
            # Integrality of the first input.
            r=(-b*pow(a,-1,d))%d
            t=d
            right=[]
            a,b,d=1,0,1
            for power in word[j:]:
                a,b,d=3*a,3*b+sign*d,d<<power
                right.append((a,b,d))
            u=2*d
            f=((d-b)*pow(a,-1,u))%u
            R=f+u*((r-f)*pow(u,-1,t)%t)
            stride=u*t
            forms=left+right
            # M lies between every lower bound and every upper bound.
            # Low x gives (x+1)/2 <= M <= x. The high z gives M <= (z-1)/2.
            lower=[(0,B,1)]+[(p,v+w,2*w) for p,v,w in forms]
            upper=[(0,C,1),(1,-1,2)]+forms
            L,H=2*B,3*C-1
            for l,m,o in lower:
                for p,v,w in upper:
                    slope=l*w-p*o
                    rhs=v*o-m*w
                    if slope>0:H=min(H,rhs//slope)
                    elif slope<0:L=max(L,-((-rhs)//slope))
                    elif rhs<0:H=L-1
                if L>H:break
            z=L+(R-L)%stride
            if z<=H:
                assert all((p*z+v)%(2*w)==w for p,v,w in forms)
                p,v,w=left[-1]
                yield j,(p*z+v)//w,(a*z+b)//d,p*stride//w,a*stride//d,1+(H-z)//stride


def check(B,C,n,sign=1,run=True):
    groups=sorted(forward(B,C,n,sign))
    assert groups==sorted(normalized(B,C,n,sign))
    counts=[0]*n
    worst=0
    for j,x,y,u,v,count in groups:
        counts[j]+=count
        if run:
            for value in range(y,y+count*v,v):
                k=0
                while value>=B:
                    value=step(value,sign)
                    k+=1
                    if k>4096:
                        raise ArithmeticError("unresolved path")
                worst=max(worst,k)
    return sum(counts),worst,len(groups),counts

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for cap,n in [(3781,38),(44247,41)]:
        print(cap,n,check(2075<<60,cap<<60,n),flush=True)
