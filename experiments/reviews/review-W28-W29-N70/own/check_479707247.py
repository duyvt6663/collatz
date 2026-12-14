import re,sys
def T(x): return (3*x+1)//2 if x&1 else x//2
x=479707247; p=[x]
while p[-1]!=1: p.append(T(p[-1]))
B=1<<29
mx=max(p); i_mx=p.index(mx)
ret=next(i for i in range(1,len(p)) if p[i]<=B)
print('step29',p[29],'step64',p[64],'bits64',p[64].bit_length(),'peak',mx,'bits',mx.bit_length(),'at',i_mx,'first<=2^29 at',ret,'reaches 1 at',len(p)-1)
rows=[tuple(map(int,r)) for r in re.findall(r'<tr><td>([0-9]+)</td><td>([0-9]+)</td><td>([0-9]+)</td>',open(sys.argv[1]).read())]
r43=[r for r in rows if r[0]==43][0]; print('row43',r43, 'same peak', r43[2]==mx)
r5=[r for r in rows if r[1]==27]; print('row for 27',r5,'(T-map peak 4616, 3n+1 peak 9232)')
print('last row',rows[-1], 'start bits',rows[-1][1].bit_length())
# a=23 check: y/3^a in (2/3,2)
y=p[29]; a=sum(v&1 for v in p[:29]); print('a',a, 2/3 < y/3**a < 2)
