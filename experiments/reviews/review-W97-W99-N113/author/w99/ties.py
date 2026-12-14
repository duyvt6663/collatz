def forward(x,n):
    odds=0
    for _ in range(n):
        odds+=x%2
        x=(3*x+1)//2 if x%2 else x//2
    return x,odds

for t in [*range(500),2**80,2**200]:
    X=9*t+5
    values={X:0}
    for j,best in enumerate([0,1,1,1,1,2]):
        assert max(values.values())==best
        assert all(forward(x,j)==(X,b) for x,b in values.items())
        updated={2*x:b for x,b in values.items()}
        updated.update({(2*x-1)//3:b+1 for x,b in values.items() if x%3==2})
        values=updated
    assert forward(32*t+17,5)==(X,2)
    assert forward(24*t+12,3)==forward(24*t+13,3)==(X,1)
    assert forward(6*t+3,1)==(X,1)
print('all finite tie checks passed')
