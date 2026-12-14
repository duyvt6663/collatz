"""Brute-force check of W30 Claim 1 over ALL x in [1, 2^k) (not only surviving starts).
For each word of length s (computed by simulating the future, not from residues), count the distinct
y = T^k(x) that produce it and compare with 2^(k-b), b = min(k, max{b: 3^b <= 2^s}).
Also checks the size step u = T^b(x) < 3^b 2^(k-b)."""
def T(v): return (3*v+1)//2 if v&1 else v//2
def word(y,s):
    w=0
    for j in range(s):
        w|=(y&1)<<j; y=T(y)
    return w
worst_ratio=0; tight=[]; fails=0; checked=0
for k in range(2,15):
    B=1<<k
    ys=set()
    for x in range(1,B):
        v=x
        for _ in range(k): v=T(v)
        ys.add(v)
    for s in range(0,k+9):
        b=0
        while 3**(b+1)<=2**s: b+=1
        b=min(k,b); m=k-b
        # size step
        for x in range(1,B):
            u=x
            for _ in range(b): u=T(u)
            if not u<3**b*2**m: fails+=1
        groups={}
        for y in ys: groups[word(y,s)]=groups.get(word(y,s),0)+1
        mx=max(groups.values()); checked+=1
        if mx>2**m: fails+=1; print("FAIL",k,s,mx,2**m)
        r=mx/2**m
        if r>worst_ratio: worst_ratio=r
        if mx==2**m and m>0: tight.append((k,s,m))
print("pairs (k,s) checked:",checked,"failures:",fails)
print("largest max/bound:",worst_ratio)
print("cases with bound attained and m>0 (first 10):",tight[:10],"count",len(tight))
