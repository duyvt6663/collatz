from screen import sample
from record import search


def run(k,j,n,seed):
    data=sample(k,j,n,seed)
    stats=[]
    for u,g in data:
        roots,nodes,depth=search(k,u,u+g-1)
        stats.append((bool(roots),nodes,depth))
    print(k,j,seed,n,sum(x for x,y,z in stats),sum(y for x,y,z in stats),
          max(y for x,y,z in stats),max(z for x,y,z in stats),flush=True)


if __name__=='__main__':
    run(29,22,1024,7423)
    run(29,22,4096,70448)
    run(29,23,4096,70449)
