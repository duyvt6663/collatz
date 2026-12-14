"""Prepare the rational tables, run and check the integer certificate."""
from fractions import Fraction as F
from pathlib import Path
import sys, subprocess
from argparse import ArgumentParser
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'reviews/review-W23-W24-W27-N65-N66/w27'))
import overlap as w

def show(x, places=10):
    a=10**places
    i=int(x*a)
    return f'{i//a}.{i%a:0{places}d}'

def prepare(row, n, cap, rate, bias, slope, S=4096):
    a,b,p,q,*_=row
    # W24 caches floor_cost by its arguments, excluding the scale.
    w.S=S
    T=rate*(n+1)*S//100000
    assert S*(n+1)//4 >= T and 0<slope<=250 and n*(bias*S//1000)>T
    top=(T-1)//(slope*S//1000)
    assert top+n<128
    w.floor_cost.cache_clear()
    l,u=w.logs(2)
    m,v=w.logs(3)
    eta=p*u-q*m+F(q,3*2075*w.UNIT-1)
    assert 4*q*eta<12 and u<F(69315,100000)
    data=[n,T,bias*S//1000,slope*S//1000,top,S]
    for z,r in w.cells(p,q,n):
        # normalized interval in units 2^(f_n+1-40)
        f=(z+n*p)//q
        x=F(z,q)*l
        e=1
        for j in range(14,0,-1): e=1+x*e/j
        lo=e*(1-2*eta)
        x=F(r,q)*u
        e=F(16,15)
        for j in range(14,0,-1): e=1+x*e/j
        hi=e
        factor=F(cap*w.UNIT,1<<(f+1-40))
        data += [f,int(lo*factor),int(hi*factor)+1,r-z]
        for j in range(n+1):
            a0,t=divmod(z+j*p,q)
            assert t+r-z<=q
            data += [a0]+[w.floor_cost(t+r-z,q,h,1) for h in range(16)]
    return ' '.join(map(str,data))+'\n'

N=49
SCALE=4096
HERE=Path(__file__).resolve().parent
# (row, fixed reference, rate in hundred-thousandths)
CASES={'A':(0,2187,15000),'B':(1,26320,13100)}

def check(case, rows):
    r,C,rate=CASES[case]
    a,b,p,q,*_=w.ROWS[r]
    assert len(rows)==N+1 and [z[0] for z in rows]==list(range(N+1))
    assert all(len(z)==4 and min(z)>=0 for z in rows)
    deficit=sum(z[3] for z in rows)
    T=rate*(N+1)*SCALE//100000
    l,u=w.logs(2)
    m,v=w.logs(3)
    assert p*b-a*q==1 and a*u<b*m and p*l>q*v
    assert (p+a-1)*u<(q+b)*m
    assert (F(p,q)+F(1,q*(q+b)))*l-v>F(1,3*C*w.UNIT)
    assert C>=2075 and u<F(69315,100000)
    eta=p*u-q*m+F(q,3*2075*w.UNIT-1)
    assert 4*q*eta<12
    # Use open groups for both rows. Leave two nT end allowances.
    loss=F((q-2*N)*T-deficit,q*(N+1)*SCALE)
    grid=1/(2*l)+F(1,q)
    R=q/(3*w.UNIT*(p*l-q*v))
    bound=R*(grid-loss)/(1-2*eta)
    zero=R*(grid-F(T,(N+1)*SCALE))/(1-2*eta)
    print(case,C,'T',T,'deficit',deficit,'period',a+p)
    for name,x in [('grid',R*grid/(1-2*eta)), ('loss',loss),
                   ('coefficient',bound), ('no deficit or ends',zero)]:
        print(name, show(x,12), '(truncated)')
    assert bound<C

def read(case):
    path=HERE/(case+'.txt')
    return [list(map(int,line.split())) for line in path.read_text().splitlines()]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    arg=ArgumentParser()
    arg.add_argument('case',choices=CASES,nargs='?')
    arg.add_argument('start',type=int,nargs='?',default=0)
    arg.add_argument('stop',type=int,nargs='?',default=N+1)
    options=arg.parse_args()
    for case in ([options.case] if options.case else CASES):
        expected=read(case)
        if options.case:
            i,j=options.start,options.stop
            assert 0<=i<j<=N+1
            r,C,rate=CASES[case]
            data=prepare(w.ROWS[r],N,C,rate,175,170)
            output=subprocess.check_output([str(HERE/'count'),str(j),str(i)],
                                           text=True,input=data)
            actual=[list(map(int,line.split())) for line in output.splitlines()]
            assert actual==expected[i:j],(actual,expected[i:j])
            print('Reproduced',case,i,j)
        check(case,expected)
