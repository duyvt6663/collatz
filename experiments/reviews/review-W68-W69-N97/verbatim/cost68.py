def fits(x,s,k):
    if not x:return True
    if x.bit_count()>s:return False
    x //= x & -x
    span=x.bit_length()
    if span<=s:return True
    if k<2:return False
    prev=0
    x-=1
    while x:
        a=x&-x
        i=a.bit_length()-1
        if span-(i-prev-1)<=s:return True
        prev=i
        x-=a
    return False

def cheap(e,s,k,both):
    w=sum(x<<i for i,x in enumerate(e))
    for r in range(int(both),len(e)):
        if not both and fits(w>>r,s,k):return r
        mask=(1<<(len(e)-r))-1
        for j in ([0] if both else range(r)):
            if fits(((w>>r)^(w>>j))&mask,s,k):return r
    return len(e)
