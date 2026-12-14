# Direct inverse endpoint enumeration, using the same grid to check pair counts.
from subprocess import check_output
P=3**65
K=2**38
LUT=2**20
def score(e,d):
    if e<31 or e>4096:return 0
    c=[16,24,32][d]
    v=min(LUT,(c*LUT+e-2)//(e-1))
    return max(0,v-(7*LUT//512))
def expected(n,cut,s):
    # Use all inverse lists of n gaps and a reduced phase scale to force matches.
    total=cost=0
    shift=1<<64
    for bits in range(1<<n):
        ones=bits.bit_count()
        if ones>s:continue
        j=t=0;left=((P-1)//2*shift//P>>30); right=0
        for i in range(n):
            t+=2-((bits>>i)&1)
            a=((3**i*pow(2,-t-1,P))%P)*shift//P>>30
            if i+j<cut:left+=a
            else:right-=a
            j+=(bits>>i)&1
        key=((left>>26)-(right>>26))%K
        total+=1
        cost+=score(key,min(2,s-ones))
    return total,cost
for n,cut,s in [(11,7,4),(16,11,6),(18,14,7)]:
    r=expected(n,cut,s)
    out=check_output(['./replay',str(n),str(cut),str(s),'1'],text=True)
    assert tuple(map(int,out.split()))==r,(n,r,out)
    print(n,r)
