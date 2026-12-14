"""Independent enumeration of full gap words at one fixed modulus."""
from pair_decode import residues, suffix_count, recover, encode
from join import step


def audit(q,r):
    m=3**q
    inv=[pow(2,-1-e,m) for e in range(2*r+2)]
    seen=bytearray(m)
    words=0
    def visit(y,left,budget):
        nonlocal words
        if not left:
            words+=1
            seen[y]=1
            return
        for e in range(2*budget+2):
            visit((3*y+1)*inv[e]%m,left-1,budget-e//2)
    visit(0,q,r)
    possible=residues(q,r)
    assert words==suffix_count(q,r)
    assert len(possible)==seen.count(1) and all(seen[u] for u in possible)
    return len(possible)


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for q in (12,14,15):
        print("audited",q,[audit(q,r) for r in range(3)])
    for x,t,count in [(502840991,114,4),(394393759,77,6),(479707247,63,9)]:
        u=x
        for _ in range(t): u=step(u)
        candidates=[]
        for i in range(12):
            v=u
            for _ in range(29):
                v=step(v)
                if v<=u:break
            else:
                if u>=1<<48:
                    candidates.append((u,sum(encode(x,u))))
            u=step(u)
        assert len(candidates)==count
        print(x,candidates)
