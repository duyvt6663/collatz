# Search backward from the first meeting. b=1 at that last step.
targets=('101010100','1010101010')
def check():
    todo=[(1,1,0,'1',False)]
    seen=set()
    accept=set()
    while todo:
        node=todo.pop()
        if node in seen:continue
        seen.add(node)
        d,z,zeros,state,hit=node
        if d==0:
            accept.add((z,zeros,hit))
            continue
        if zeros==2:continue
        for b in (0,1):
            u=state+str(b)
            if u=='1011':u='101'
            if u in targets:continue
            if not any(t.startswith(u) for t in targets):u='X'
            for a in (0,1):
                h=d+b-a
                if 0<=h<=2:
                    e,r=divmod(2*z+3**d*b-a,3**a)
                    if r or (h and e%3==0):continue
                    todo.append((h,e,0 if b else zeros+1,u,hit or h==2))
    print(len(seen),accept)
    assert all(not high for _,_,high in accept)
check()
