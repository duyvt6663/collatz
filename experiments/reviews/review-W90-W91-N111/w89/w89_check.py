from horizon import B,P,Q,R,S,L,l,M,m,theta
n,a=P+R,Q+S
assert n*S-a*R==1 and 2*R<n
g,G=B*(S*M-R*l),B*(S*m-R*L)
z,Z=B*(n*L-a*m),B*(n*l-a*M)
assert 11033906236 < g < G < 11033906240
assert 0 < z < Z < theta*a/3
assert 2*g+z-theta*(Q-S)/3 > 23*10**9
assert g+z-theta*Q/3 > 2*10**6
r=10**7
assert 3*(g+z-r)*100000 > 28736*a
assert (3*(g+z-r)-theta*(Q-10**9)-440)*100000 > 52498*10**9
assert 52498*1905 > 100000*1000
assert (3*(11050000000-2*g-z+2*r)+theta*Q+220)/theta < 186029000
