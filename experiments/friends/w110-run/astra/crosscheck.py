"""Second count using inverse affine maps and pairs below a cutoff."""
from join import G, verify

def check():
    # First half maps a middle state z to a*z+b. Second maps 1 to z.
    M=1<<1009
    inv=pow(3,-1,M)
    def invert(g,x):
        for step in g[::-1]:
            x=((x<<int(step))-1)*inv%M
        return x
    maps=[((invert(g,1)-invert(g,0))%M,invert(g,0)) for g in G]
    assert len(set(a for a,b in maps))==1
    a6=pow(maps[0][0],6,M)
    left=[0]
    right=[1]
    for _ in range(6):
        left=[(a*x+b)%M for x in left for a,b in maps]
        right=[(a*x+b)%M for x in right for a,b in maps]
    left.sort()
    right=sorted(a6*x%M for x in right)
    assert len(left)==len(right)==7**6
    def less(t):
        j=len(right)
        count=0
        for x in left:
            while j and x+right[j-1]>=t:
                j-=1
            count+=j
        return count
    wrap=less(M)
    def below(t):
        return less(t)+less(M+t)-wrap
    print("all pairs",len(left)*len(right))
    for j in [973,974,975,980,990,1009]:
        print(j,below(1<<j))
    assert below(1<<973)==0 and below(1<<974)>0
    witness=invert(''.join(G[int(d)] for d in '025266652220'),1)
    assert below(witness)==0 and below(witness+1)==1
    verify(witness,'025266652220')

if __name__=="__main__":
    check()
