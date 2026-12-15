"""Reduced-depth rerun of the author's counts.py and lift.py functions, imported/exec'd unchanged."""
import sys, time, pathlib
sys.path.insert(0, '/Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W184-W187/author')
import counts  # unchanged module; its __main__ block is not run
src = pathlib.Path('/Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W184-W187/author/lift.py').read_text()
defs = src.split('\nfor n in (12,16')[0]   # verbatim function definitions of lift.py
ns = {}; exec(defs, ns)
t=time.time(); counts.verify(); print('counts.verify() passed', round(time.time()-t,2),'s')
for n in (12,16,20,24,28):
    t=time.time()
    cap=128*4**n
    data=counts.starts(n,cap)
    ref=list(map(int,pathlib.Path(f'/Users/duyvt6663/orca/projects/collatz/experiments/reviews/review-W184-W187/src/seeds{n}.txt').read_text().split()))
    rows=[ns['lifetime'](z) for z in data]
    small=sum(z<=4**n for z in data)
    line=[n,len(data),small,max(rows)[0],data==ref]
    if n in (12,20):
        line.append(sorted(ns['midpoints'](n//2,cap))==data)
    print(*line, round(time.time()-t,2),'s', flush=True)
