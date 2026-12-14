from horizon import B, F, P, Q, R, S, L, m
N,A=P+R,Q+S
E=F(N,3*B)
z=B*(N*L-A*m)
assert 0<E<F(1,10**10)
def needed(v):
    return int(4*z-(N//81+1)*50*B/v)+1
assert needed(27*B*(1-E))==3615985952
assert needed(F(16*B))==189853205
