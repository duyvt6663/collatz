"""Exact replay of independently chosen pairs. Compare normalized cubes."""
from itertools import product

def replay(word):
    bits="11"+"".join("011" if letter=="0" else "101" for letter in word)
    N=len(bits)
    D=1<<N
    a,c=1,0
    for j,b in enumerate(bits):
        if b=="1":
            a,c=3*a,3*c+(1<<j)
    x=D+(-c*pow(a,-1,D))%D
    y=x
    for j in range(N+1):
        assert x**3*9**j<=y**3*8**j<=(3*(x+9))**3*9**j
        if j<N:
            assert y%2==int(bits[j])
            y=(3*y+1)//2 if y%2 else y//2
    assert 27*1000000 < x
    return x
if __name__=="__main__":
    words=list(product("01",repeat=10))
    starts={replay(w) for w in words}
    assert len(starts)==len(words)
    print(len(starts),"distinct starts, each with 32 decisions, upper factor < 3.000001")

