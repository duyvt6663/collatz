def T(v):
    return (3*v+1)//2 if v%2 else v//2
s={2:0}
for i in range(1,41):
    s={**{2*v:k for v,k in s.items()},
       **{(2*v-1)//3:k+1 for v,k in s.items() if v%3==2}}
    assert max(s.values())==(i+1)//2
starts=[2,3,7,9,39,123,219,519]
for x in starts:
    assert s[x]==20
    d=[0]
    for i in range(40):
        d.append(d[-1]+x%2-i%2)
        x=T(x)
    assert min(d)==d[-1]==0 and max(d)<=2 and x==2
assert max(d)==2
print('verified',starts)
