from pathlib import Path
from record import search
from screen import gain


def verify(totals,upper):
    rows=Path(totals).read_text().splitlines()
    assert len(rows)==28
    for i,row in enumerate(rows,2):
        k,f,g,c,n,r=map(int,row.split())
        assert k==i and r<=n and c<=g
        assert (2*(f+c)>1<<(2*k))==(k==5)
    print("29-bit totals",f+g,f+c,n,r)
    top=Path(upper).read_text().splitlines()
    assert len(top)==22
    for row in top:
        u,g,c=map(int,row.split())
        assert g==gain(29,u) and c in (0,g)
        z=u if c else u+g-1
        roots,nodes,d=search(29,u,z)
        assert bool(roots)==bool(c)
        print(u,c,roots,nodes,d,flush=True)


if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError("Assertions required")
    verify(*sys.argv[1:])
