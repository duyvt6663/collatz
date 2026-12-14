"""Longest consecutive odd run in some [M,2M), low <= M <= cap."""

def advance(x,sign):
    n=3*x+sign
    return n//(n&-n)


def valid(seq,low,cap):
    return min(seq)>=low and max(seq)<2*min(min(seq),cap)


def longest(low,cap,sign,collect=None):
    assert 5<=low<=cap and sign in (1,-1)
    states=[([(1,0,1)],low,2*cap-1)]
    history=[]
    while states:
        if len(history)>=120:
            raise RuntimeError("no termination certificate")
        nxt=[]
        count=0
        for forms,lo,hi in states:
            b,c,d=forms[-1]
            mod=2*d
            first=lo+((d-c)*pow(b,-1,mod)-lo)%mod
            assert first<=hi
            count+=1+(hi-first)//mod
            witness=first
            if collect is not None:
                collect(len(forms),first,hi,mod,b,c,d)
            for power in (2,4):
                B,C,D=3*b,3*c+sign*d,power*d
                # low <= (B*x+C)/D < 2*cap
                L=max(lo,-((C-low*D)//B))
                H=min(hi,(2*cap*D-C-1)//B)
                for u,v,w in forms:
                    # Both comparisons are strict, with integer numerators.
                    for a,z in [(B*w-2*u*D,2*v*D-C*w),
                                (u*D-2*B*w,2*C*w-v*D)]:
                        # a*x < z
                        if a>0:H=min(H,(z-1)//a)
                        elif a<0:L=max(L,z//a+1)
                        elif z<=0:H=L-1
                if L<=H and L+((D-C)*pow(B,-1,2*D)-L)%(2*D)<=H:
                    nxt.append((forms+[(B,C,D)],L,H))
        history.append((len(states),count))
        states=nxt
    seq=[witness]
    while len(seq)<len(history):
        seq.append(advance(seq[-1],sign))
    assert valid(seq,low,cap)
    return len(seq),seq,history


def descend(n,cap):
    low=2075<<60
    worst=total=0
    def check(size,x0,xmax,stride,b,c,d):
        nonlocal worst,total
        if size!=n:
            return
        for x in range(x0,xmax+1,stride):
            y,r=divmod(b*x+c,d)
            assert r==0 and y%2 and y>=low
            total+=1
            k=0
            while y>=low:
                y=3*y+1
                y >>= (y&(-y)).bit_length()-1
                k+=1
                if k>4096:
                    raise RuntimeError("unresolved")
            if k>worst:
                worst=k
    _,_,hist=longest(low,cap<<60,1,check)
    assert total==hist[n-1][1]
    return total,worst


if __name__=='__main__':
    for sign in (1,-1):
        for cap in (2075,3781,44247):
            length,seq,h=longest(2075<<60,cap<<60,sign)
            print(sign,cap,length,seq[0],min(seq),max(seq),h[-4:])
