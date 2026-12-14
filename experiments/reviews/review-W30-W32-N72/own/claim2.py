"""Independent check of W30 Claim 2 (every word is realized on a path that stays above 2^k)."""
def T(v): return (3*v+1)//2 if v&1 else v//2
def word(y,s):
    w=''
    for _ in range(s):
        w+=str(y&1); y=T(y)
    return w
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
# (a) the family: first k-3 steps odd, y_k formula, survival through step k, by direct simulation
yk={}
for k in range(8,402,2):
    x=7*2**(k-3)-1; v=x; B=2**k
    for i in range(1,k+1):
        v=T(v); assert v>B,(k,i)
    assert v==(7*3**(k-2)+1)//8
    yk[k]=v
    if k>=10: assert yk[k]==9*yk[k-2]-1
    assert yk[k]>2**(k+(k-8)//2)       # y_k > 2^(k+s) for k >= 8+2s
print("family checked for even k in [8,400]")
# (b) valuation: v2((9^(2^j)-1)/8) = j and the orbit of F(y)=9y-1 has exact period 2^s mod 2^s
for j in range(0,25): assert v2((9**(2**j)-1)//8)==j
for s in range(1,19):
    M=2**s; y=yk[8]%M; seen=set()
    for _ in range(M): seen.add(y); y=(9*y-1)%M
    assert len(seen)==M and y==yk[8]%M
print("valuations j<=24 and full periods s<=18 checked")
# (c) every word of length s<=10 occurs exactly once among the 2^s consecutive even lengths
#     k = 8+2s, ..., 8+2s+2(2^s-1); then the whole path is replayed for the realizing start
total=0
for s in range(0,11):
    k0=8+2*s
    ks=[k0+2*i for i in range(2**s)]
    y=(7*3**(k0-2)+1)//8; first={}
    for k in ks:
        w=word(y,s)
        assert w not in first, (s,w)
        first[w]=k
        y=9*y-1
    assert len(first)==2**s
    for w,k in first.items():
        x=7*2**(k-3)-1; v=x; B=2**k
        for i in range(1,k+s+1):
            v=T(v); assert v>B,(s,w,k,i)
            if i==k: assert word(v,s)==w
        total+=1
    print("s=%d: all %d words realized, largest k=%d (< 2s+8+2^(s+1)=%d)"%(s,2**s,max(first.values()),2*s+8+2**(s+1)))
print("replayed",total,"constructed paths through step k+s")
