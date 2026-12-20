"""Independent check of the definitions used in Collatz/MeanCriterion.lean against the table in N2477.
signedSum(b, t) = sum over 1 <= x < 2^b of (2 K_t(x) - t), K_t = number of odd inputs among the first t shortcut steps.
Also checks the two window lemmas on every start below 2^13:
  window_lower:        z < 2^m             =>  L < 2 k + m
  window_lower_never:  orbit avoids 1 for the first L steps, z < 2^m  =>  4 L < 7 k + 4 m
with m the bit length of z, for every L up to 300."""
def T(y): return y//2 if y%2==0 else (3*y+1)//2
def signed_sum(b,t):
    tot=0
    for x in range(1,1<<b):
        y=x;k=0
        for _ in range(t):
            k+=y&1; y=T(y)
        tot+=2*k-t
    return tot
print(' b  signedSum(b, 5b)   mean/b')
for b in (10,12,14,16):
    s=signed_sum(b,5*b)
    print(f'{b:2d}  {s:14d}   {s/((1<<b)-1)/b:.5f}')
viol=0; cases=0; worst1=10**9; worst2=10**9
for z in range(1,1<<13):
    m=z.bit_length()            # z < 2^m
    y=z;k=0;alive=True
    for L in range(0,301):
        # here k = oddCount(z, L), y = T^L z, alive = no visit to 1 among T^0..T^{L-1}
        assert L < 2*k+m; worst1=min(worst1,2*k+m-L)
        if alive:
            assert 4*L < 7*k+4*m; worst2=min(worst2,7*k+4*m-4*L); cases+=1
        if y==1: alive=False
        k+=y&1; y=T(y)
print('window lemmas: all starts below 2^13, L <= 300: no violation;',cases,'windows avoid 1;')
print('  smallest slack 2k+m-L =',worst1,'; smallest slack 7k+4m-4L =',worst2)
