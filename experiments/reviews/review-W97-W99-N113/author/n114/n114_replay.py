N=217976794617
B=2075<<60
K=1054
S=10**12
# Split at the smallest phase. At offset h its reciprocal is
# bounded by 2^h/3^ceil(h log_3(2)), with signed exponents.
def profile(right):
    u=v=1
    result=[0]
    for n in range(1,K):
        if right:
            u*=2
            if u>v: v*=3
        else:
            v*=2
            if 3*u<=v: u*=3
        assert u<=v<3*u
        result.append(result[-1]+(S*u+v-1)//v)
    return result
p,q=profile(True),profile(False)
def cap(n):
    return max(S+p[j]+q[n-1-j] for j in range(n)) if n else 0
a=(1000*cap(K))//(K*S)+1
r=max(1000*cap(j)-a*S*j for j in range(K))
print(a,r/S/1000,cap(K)/K/S)
assert a==608
for j in range(K+1):
    slack=1200 if j<K else 0
    assert 1000*cap(j)*3*B <= (608*j+slack)*S*(3*B-K)
assert 30*1000+1200*26<608*4*26 and 8*1000<608*26
# log x = 2 sum_{j odd} t^j/j, t=(x-1)/(x+1).
# Round each term down on a grid of size 10^-60, tail under one unit.
G=10**60
def logfloor(x):
    return sum(2*G*(x-1)**j//(j*(x+1)**j) for j in range(1,221,2))
assert 4*G<2**221
A=137528045312
assert 4*B*(N*logfloor(2)-A*(logfloor(3)+111))>8599451764*G
assert 10**10*N<3*B
# 27*B*(1-E) and 16*B.  Multiply all bounds by 1000.
for t,u in [(27*(3*B-N),3*B),(16,1)]:
    lower=27*(8599451764000*t-(608*N+1200)*u)
    print('low weight exceeds',lower//(26000*t))
    slack=1200 if u!=1 else 2400
    print("low dates >=",(lower-26*slack*t)//(26*608*t)+1)
assert 16*1000+1200*16<608*4*16 and 8*1000<608*16
for K,R,L,C in [(484,128924,40228,102913),(1053,474449,533825,612486)]:
    print("minima >=",(328500244-2*K-R-L)//C+1)
