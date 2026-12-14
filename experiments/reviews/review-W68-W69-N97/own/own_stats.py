# own_stats.py - compare own exact orders with the verbatim batch, then recompute W68's summary means.
import json
from statistics import mean, median
batch={}
for line in open('../verbatim/batch68.jsonl'):
    n,u,j,e,ans=json.loads(line); batch[(n,j)]=([a[0] for a in ans],u)
own={}
for line in open('own_orders.out'):
    n,j,r0,r1,r2,cap,anc=map(int,line.split()); own[(n,j)]=(r0,r1,r2,cap,anc)
# cheap/anchored from the verbatim summary are not stored in the jsonl; compare orders only
mism=[k for k in own if list(own[k][:3])!=batch[k][0]]
print('words',len(own),'order mismatches vs batch68',len(mism))
# distinct starts: keep longest length per start
start={}
for (n,j),(_,u) in batch.items():
    if j==0: start[u]=max(start.get(u,0),n)
groups={'all34':list(range(24,58)),'distinct27':sorted(start.values()),'distinct>=40':[n for n in sorted(start.values()) if n>=40]}
names=['r0','r1','r2','capped','anchored']
for g,ns in groups.items():
    print(g,len(ns))
    for i,lab in enumerate(names):
        x=[own[(n,0)][i] for n in ns]
        y=[own[(n,j)][i] for n in ns for j in range(1,65)]
        lo=sum(own[(n,0)][i]<median([own[(n,j)][i] for j in range(1,65)]) for n in ns)
        eq=sum(own[(n,0)][i]==median([own[(n,j)][i] for j in range(1,65)]) for n in ns)
        print('  %-8s minima %.3f controls %.3f  below/at/above control median %d/%d/%d'%(lab,mean(x),mean(y),lo,eq,len(ns)-lo-eq))
n=57
X=[own[(n,j)] for j in range(65)]
print('n=57 minimum',X[0],'controls with r2<=25:',sum(x[2]<=25 for x in X[1:]),' controls with anchored<=46:',sum(x[4]<=46 for x in X[1:]))
# order as a fraction of length, for comparison with W69's 0.0536
print('r2/n for minima at n=57: %.3f; mean r2/n over controls at n=57: %.3f'%(X[0][2]/57,mean(x[2] for x in X[1:])/57))
