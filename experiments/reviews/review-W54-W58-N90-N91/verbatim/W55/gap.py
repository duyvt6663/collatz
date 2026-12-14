from functools import lru_cache
from meeting import walk

def seed(s):
    B=a=0
    for j,digit in enumerate(s):
        if digit=='1':
            B=B*3+(1<<j)
            a+=1
    return -B*pow(3**a,-1,1<<len(s))%(1<<len(s))

def find(n,family=3):
    # G and F count all even decisions in the longer and shorter paths.
    H=[(3**a).bit_length()-1-a for a in range(n+1)]
    for G in range(n-1,0,-1):
        a=n-G
        if G>H[a]:continue
        for F in range(G-1,-1,-1):
            @lru_cache(None)
            def search(j,gleft,fleft,C):
                if j==0:return ('','') if gleft==fleft==0 else None
                for g in range(max(0,gleft-H[j-1]),gleft+1):
                    if family==3 and ((j==1 and g!=0) or (j==2 and not g)):continue
                    for f in range(max(0,fleft-H[j-1]),fleft+1):
                        if j==a and g==f:continue
                        num=(C<<(1+g+f))+(1<<(F-fleft+f))-(1<<(G-gleft+g))
                        if num%3:continue
                        ans=search(j-1,gleft-g,fleft-f,num//3)
                        if ans is not None:
                            u,v=ans
                            return u+'1'+'0'*g,v+'1'+'0'*f
                return None
            result=search(a,G,F,0)
            search.cache_clear()
            if result:
                u,v=result
                z=seed(u)
                X,az,p=walk(z,n)
                y=seed(v)
                Y,ay,q=walk(y,len(v))
                k,r=divmod(X-Y,3**a)
                assert not r and p and q and az==ay==a and (family is None or z%8==family)
                y+=k<<len(v)
                while y<=0 or y>=z:
                    y+=1<<len(v)
                    z+=1<<len(u)
                assert walk(z,len(u))==walk(y,len(v))
                return z,y,u,v
    return None

if __name__=='__main__':
    for n in range(3,52):
        result=find(n)
        print(n,result,flush=True)
        if result:break
