from engine import *
N=30; path=[5]
for _ in range(N): path.append(T(path[-1],-1))
best,M=winners(path[N],N,-1)
for i in range(N): print(i, path[i], sorted(M[N-i]), best[N-i])
