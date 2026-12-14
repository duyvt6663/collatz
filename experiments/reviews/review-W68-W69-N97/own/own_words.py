# own_words.py - extract (n, sample index, 0/1 word) from the verbatim batch and check the controls.
import json, sys
from collections import Counter
rows=[json.loads(l) for l in open(sys.argv[1])]
ref={}
for n,u,j,e,ans in rows:
    assert len(e)==n and not any(a and b for a,b in zip(e,e[1:]))
    if j==0:
        ref[n]=(u,e)
        v=int(u)+1                       # v = u+1 runs 8v' = 9v - e with e = 1 for A
        for x in e:
            assert v%8==x; v=(9*v-x)//8
    assert sum(e)==sum(ref[n][1])
    print(n,j,''.join(map(str,e)))
c=Counter(n for n,*_ in rows)
assert set(c.values())=={65} and sorted(c)==list(range(24,58)), c
print('ok', len(rows), file=sys.stderr)
