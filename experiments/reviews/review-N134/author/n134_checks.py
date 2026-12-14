from collections import Counter
def T(x):
    return (3*x+1)//2 if x%2 else x//2
counts=Counter()
for X in range(1,513):
    states={X:0}
    stable=near={X}
    for n in range(1,31):
        states={**{2*v:a for v,a in states.items()},
                **{(2*v-1)//3:a+1 for v,a in states.items() if v%3==2}}
        c=max(states.values())
        stable={x for x,a in states.items() if a==c and T(x) in stable}
        near={x for x,a in states.items() if a>=c-1 and T(x) in near}
        if not stable: break
        y,=stable
        winning={x for x in near if states[x]==c}
        assert winning<={y,y+1,y+2}
        counts[tuple(sorted(x-y for x in winning))]+=1
print(counts)
def verify(seed,other,n):
    images=[]
    for y in (seed,other):
        p=[y]
        for _ in range(n): p.append(T(p[-1]))
        images.append(p)
    x,y=images
    assert x[-1]==y[-1]
    states={x[-1]:0}; d=[0]
    for i in reversed(range(n)):
        states={**{2*v:a for v,a in states.items()},
                **{(2*v-1)//3:a+1 for v,a in states.items() if v%3==2}}
        assert states[y[i]]==max(states.values())
        d.insert(0,states[y[i]]-states[x[i]])
    print(x,y,d)
verify(523,516,9)
verify(26,24,4)
verify(37,36,5)
verify(38,36,5)
