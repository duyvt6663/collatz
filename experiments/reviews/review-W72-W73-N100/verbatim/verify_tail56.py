def lifts(n):
    def visit(j,r,v,first,last):
        if j==n:
            yield r,v,first,last
            return
        for d in (0,1):
            if d==last==0:continue
            a=(-d-v)%8
            yield from visit(j+1,r+(a<<(3*j)),(9*(v+a*9**j)+d)//8,d if j==0 else first,d)
    yield from visit(0,0,0,-1,-1)
