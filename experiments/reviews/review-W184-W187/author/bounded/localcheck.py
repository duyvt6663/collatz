"""Exhaust the necessary impulse-weight tests of transducer.md for small windows."""
from fractions import Fraction as F
from itertools import product

r=F(9,8)
for h in [1,2,3]:
    for k in range(4):
        def allowed(w):
            return "1"*(h+1) not in "".join(map(str,w))
        windows=[w for w in product((0,1),repeat=k+1) if allowed(w)]
        def index(w):
            return windows.index(tuple(w))
        tests=[]
        for w in windows[1:]:
            z=(0,)*k+w+(0,)*k
            factors=[index(z[i:i+k+1]) for i in range(len(z)-k)]
            weight=sum(b*r**(-i) for i,b in enumerate(w))
            tests.append((factors,weight))
        accepted=[]
        for rule in product((0,1),repeat=len(windows)):
            if rule[0]:continue
            def alpha_num(test):
                return sum(rule[j]*(9**(2*k-i))*(8**i) for i,j in enumerate(test[0]))
            # Last nonzero input digit of the first test occurs at k.
            s=alpha_num(tests[0])
            if s and all(alpha_num(t)*tests[0][1]==t[1]*s for t in tests):
                accepted.append(rule)
        expected=[tuple(w[j] for w in windows) for j in range(k+1)]
        if h==1:expected += [tuple(w[j]+w[j+1] for w in windows) for j in range(k)]
        assert set(accepted)==set(expected)
        print(f'H={h} k={k}: {len(accepted)} codes')
