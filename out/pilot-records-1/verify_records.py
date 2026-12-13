#!/usr/bin/env python3
"""Independent replay of every record in a records TSV using Python big integers.
Also checks monotonicity and the local E01/A284668 checkpoints. This verifies
that each listed record has the stated delay; it does not by itself re-prove
that no smaller unlisted start has a larger delay (that is the exhaustive
search's job)."""
import csv, sys, math
path = sys.argv[1] if len(sys.argv) > 1 else 'records-1e9.tsv'

def delay(n):
    x = n
    s = 0
    while x != 1:
        if x & 1:
            x = 3*x + 1
        else:
            x //= 2
        s += 1
    return s

rows=[]
with open(path) as f:
    for line in f:
        line=line.strip()
        if not line or line.startswith('#'): continue
        a,b=line.split()
        rows.append((int(a),int(b)))
assert rows and rows[0]==(1,0), rows[:1]
for i,(n,d) in enumerate(rows):
    got=delay(n)
    assert got==d, (n,d,got)
    if i:
        assert n>rows[i-1][0], ('not increasing n',rows[i-1],(n,d))
        assert d>rows[i-1][1], ('not increasing delay',rows[i-1],(n,d))
# Checkpoints independently computed here plus local published/local-map values.
checks={2:1,3:7,27:111,837799:524,8400511:685,63728127:949,670617279:986}
for n,d in checks.items():
    assert delay(n)==d,(n,d,delay(n))
# Exact comparison with E01's tools/records-1e7.tsv delay rows.
e01=[]
with open('../../tools/records-1e7.tsv') as f:
    for row in csv.reader(f,delimiter='\t'):
        if row and row[0]=='delay': e01.append((int(row[1]),int(row[2])))
ours_below=[(n,d) for n,d in rows if n<10_000_000 and n!=1]
assert ours_below==e01, 'mismatch with E01 below 1e7'
print(f'PASS: {len(rows)} records replayed with Python big integers')
print(f'PASS: each record start and delay strictly increasing')
print(f'PASS: {len(ours_below)} non-baseline delay records below 10^7 exactly match tools/records-1e7.tsv (E01)')
print('PASS: checkpoints 2->1, 3->7, 27->111, 837799->524, 8400511->685, 63728127->949, 670617279->986')
# Local map RW47 says A006877 has 44 terms shown through 837799.
assert len([n for n,d in rows if n <= 837799]) == 44
assert rows[43] == (837799,524)
print('PASS: first 44 terms end at 837799, matching the local A006877/RW47 summary')
# Local map RW48 (A284668): largest-delay start below 10^p.
a284668 = {1:9,2:97,3:871,4:6171,5:77031,6:837799,7:8400511,8:63728127,9:670617279}
for p,expected in a284668.items():
    best=max((x for x in rows if x[0] < 10**p),key=lambda t:t[1])
    assert best[0] == expected, (p,best,expected)
    print(f'PASS: A284668 below 10^{p}: start={best[0]} delay={best[1]}')
print(f'last record: n={rows[-1][0]} delay={rows[-1][1]}')
