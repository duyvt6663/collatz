from fractions import Fraction as F
D=1-F(217976794617,3*(2075<<60))
def phase(j):
    p=F(3)**j
    while p<1:p*=2
    while p>=2:p/=2
    return 1/p
G=max(sum(phase(j-i) for j in range(65)) for i in range(65))/(1-F(65,3*(2075<<60)))
assert 3062152*(2*G+1/(3*D)) < 291333700
