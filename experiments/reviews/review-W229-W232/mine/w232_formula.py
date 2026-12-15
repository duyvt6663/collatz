import sys
sys.path.insert(0,'.')
from examples import walk, inverse_first_date, shortlist_first_date_lower
for (x,u,j,s,extra,exh) in [(45888236199,51624265727,36,34,242,True),
        (223162778500342097070304221330327463,238309080361449299947634439477258879,117,107,188,False)]:
    a=walk(x,j+1); b=walk(u,s); Y=min(a[1:j+1])-1; L=72*Y+extra
    p=max(i for i in range(s+1) if b[i]>=L); A=b[p]; tau=s-p
    ok_not_earlier=shortlist_first_date_lower(A,Y,p)[0]
    print('A date',p,'tau',tau,'d_Y(A)+tau',p+tau,'=s',s,'| no route to A shorter than',p,':',ok_not_earlier,
          '| exhaustive d_Y(A):', inverse_first_date(A,Y,p)[0] if exh else 'skipped')
