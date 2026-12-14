def successes(k,h,a,c):
    B=1<<k
    H=B<<h
    hits=0
    for y in range(B+1,2*B):
        if y%a==0:continue
        for _ in range(k-7):
            y=(a*y+c)//2 if y%2 else y//2
            if y<=B:break
            if y>H:
                hits+=1
                break
    return hits


if __name__=='__main__':
    for a,c in ((3,1),(3,-1),(5,1)):
        print(a,c,successes(18,4,a,c))
