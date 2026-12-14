import sys
f=open(sys.argv[1]).read().split('\n'); n=int(sys.argv[2])
o=int(f[0]); rows=[list(map(int,l.split())) for l in f[1:n+1]]
m=o+sum(sum(r)/len(r) for r in rows)
print(int(m))
