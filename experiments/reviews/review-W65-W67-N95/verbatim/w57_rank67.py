v = 1757005233341168997617774376331015505288
e = []
for _ in range(57):
    e.append(v%8)
    v = 9*v//8
assert set(e)=={0,1} and not any(x*y for x,y in zip(e,e[1:]))
assert v%8==5
for n in (56,57):
    k = (n+1)//2
    rows = [sum(e[i+j]<<j for j in range(k)) for i in range(n-k+1)]
    for j in range(k):
        h = next(i for i in range(j,len(rows)) if rows[i]>>j&1)
        rows[j],rows[h] = rows[h],rows[j]
        for i in range(len(rows)):
            if i!=j and rows[i]>>j&1:
                rows[i] ^= rows[j]
    assert rows[:k]==[1<<i for i in range(k)]
    print(n,len(rows),k,'full column rank')
