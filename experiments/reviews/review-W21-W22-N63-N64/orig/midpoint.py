"""Check the arithmetic of a low run from its middle odd state."""
from position_tensor import B, past_residue


def words(n):
    # All contiguous exponent sums must be floor or ceiling of d*log2(3).
    bounds = [0]
    for d in range(1,n):
        f = (3**d).bit_length()-1
        assert 2**f*B**d < (3*B-1)**d
        assert (3*B+1)**d < 2**(f+1)*B**d
        bounds.append(f)
    def extend(s):
        k=len(s)
        if k==n:
            yield [b-a for a,b in zip(s,s[1:])]
            return
        for t in [bounds[k],bounds[k]+1]:
            if all(t-u in (bounds[k-i],bounds[k-i]+1) for i,u in enumerate(s)):
                yield from extend(s+[t])
    yield from extend([0])


def groups(n,cap,sign):
    m=n//2
    for word in words(n):
        # For z at the middle, represent every state as (a*z+b)/d.
        forms=[(1,0,1)]
        a,b,d=forms[0]
        for j in reversed(word[:m]):
            a,b,d=a<<j,(b<<j)-sign*d,3*d
            forms.append((a,b,d))
        a,b,d=forms[0]
        for j in word[m:]:
            a,b,d=3*a,3*b+sign*d,d<<j
            forms.append((a,b,d))
        # The endpoint must be odd. The preceding m moves fix z modulo 3**m.
        mod=2*d
        future=(d-b)*pow(a,-1,mod)%mod
        past=past_residue(word[:m],sign)
        t=3**m
        r=future+mod*((past-future)*pow(mod,-1,t)%t)
        stride=mod*t
        lo=max(-((v-B*w)//u) for u,v,w in forms)
        hi=min((2*cap*w-v-1)//u for u,v,w in forms)
        # Each state must be strictly less than twice every other state.
        for u,v,w in forms:
            for U,V,W in forms:
                slope=u*W-2*U*w
                rhs=2*V*w-v*W
                if slope>0: hi=min(hi,(rhs-1)//slope)
                if slope<0: lo=max(lo,rhs//slope+1)
                if slope==0 and rhs<=0: hi=lo-1
        z=lo+(r-lo)%stride
        if z<=hi:
            assert all((u*z+v)%(2*w)==w for u,v,w in forms)
            assert a*stride==2*3**(n-1)*d
            yield (a*z+b)//d,1+(hi-z)//stride


def certify(n,cap,sign):
    if not __debug__:
        raise RuntimeError("Use assertions")
    step=2*3**(n-1)
    total=worst=0
    for start,count in groups(n,cap<<60,sign):
        total+=count
        for y in range(start,start+step*count,step):
            k=0
            while y>=B:
                y=3*y+sign
                y//=y&-y
                k+=1
                if k>4096:
                    raise RuntimeError("Unresolved trajectory")
            worst=max(worst,k)
    return total,worst


if __name__=='__main__':
    for n,cap in [(38,44247),(35,3781)]:
        print(n,cap,certify(n,cap,1),flush=True)
