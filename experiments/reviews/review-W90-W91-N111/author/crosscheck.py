"""Check both one-sided drift bounds at each possible length."""
from bounds import B,F,L,l,M,m,estimate
for K in [83,484,1053,24726]:
    row=estimate(K)
    err=F(K,3*B)
    for h in range(1,K+1):
        e=h*L//m
        lo=h*L-e*m
        hi=(e+1)*M-h*l
        assert min(lo,hi)>F(1,100000)+err
        assert (lo-err)*row.right>=h
        assert (hi-err)*row.left>=h
    print('both signs passed through',K)
