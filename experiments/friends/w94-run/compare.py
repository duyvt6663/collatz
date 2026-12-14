"""Check the unmodified and counted replays against independent output."""
from pathlib import Path
from subprocess import check_output,run
from fractions import Fraction as F
from collections import Counter
import re
assert __debug__
def lines(path):
    return Path(path).read_text().splitlines()
def compile_probe(name,source):
    path=Path('scratch')/name
    path.with_suffix('.cpp').write_text(source)
    run(['c++','-std=c++17','-O2','-pthread',str(path.with_suffix('.cpp')),'-o',path],check=True)
    return list(map(int,check_output([path]).split()))

# Include only the library portion of each standalone file in temporary builds.
a=compile_probe('a',Path('astra/interval.cpp').read_text().split('int main(')[0]+'''
int main(){
    bits=76; prep();
    for(int k=0;k<=8;k++) for(int i=0;i<m[k];i++) printf("%llu\\n",(unsigned long long)f[k][i]);
    Count c;c.visit(0,0,0,0,0,true);
    for(auto p:jobs) printf("%u\\n",unsigned(p.r));
}''')
f=list(map(int,check_output(['scratch/independent','table']).splitlines()[9:]))
assert len(f)==9841 and a[:9841]==f
print('identical factors',len(f),'above baseline',sum(v>1<<22 for v in f))
i=compile_probe('i',Path('independent.cpp').read_text().split('int main(')[0].replace(
    'cout<<"level "','if(false) cout<<"level "')+'''
int main(){
    prepare();Counts c;vector<Node> q;
    c.scan({0,0,0,0},25,&q);
    for(auto n:q) if(n.x<(U(1)<<24)) number(n.x)<<"\\n";
}''')
assert sorted(i)==sorted(a[9841:]) and len(set(i))==792
print('identical surviving residues at 24',len(i))
# No floor + 2 ambiguity about descent or a crossing through 76.
B=2075<<60
for j in range(1,77):
    for k in range(j+1):
        m=F(3**k,2**j)
        if m<1: assert int(m*(1<<22))+2 < 1<<22
        if m<6: assert m/(1-F(j,3*B))<6
        assert m!=6 and m!=1

replay=lines('astra-4.txt')
counted=lines('instrumented-0.txt')
ref=replay[replay.index(next(r for r in replay if r.startswith('best '))):]
assert counted[counted.index(ref[0]):][:len(ref)]==ref
assert all(x in ref for x in lines('astra/expected.txt'))
assert len(ref)==77
assert ref==lines('astra/full.log')
data=lines('independent-0.txt')
def section(header,n):
    p=data.index(header)+1
    return [list(map(int,l.split())) for l in data[p:p+n]]
tree=section('depth seen high low predecessor live',77)
direct=section('step high low predecessor passed',75)
assert [r[0] for r in tree]==list(range(77))
assert [r[0] for r in direct]==list(range(76,151))
assert tree[24][-1]==len(i)
def tagged(arr,tag):
    return [list(map(int,l.split()[1:])) for l in arr if l.startswith(tag+' ')]
assert tagged(counted,'tree')==[[j,h,l,p] for j,seen,h,l,p,live in tree]
assert tagged(counted,'direct')==[r[:-1] for r in direct]
assert tagged(counted,'first')==tagged(data,'first')
assert [list(map(int,l.split())) for l in ref[1:-1]]==[[r[0],r[-1]] for r in direct]
best,nodes,leaves,hi,ex=map(int,re.findall(r'\d+',ref[0].replace('2^64','')))
done,bad,dbest,example,latest,latestX=map(int,re.findall(r'\d+',data[-1]))
assert nodes==sum(r[-1] for r in tree[:-1])
assert leaves==tree[-1][-1]-int(next(r for r in data if r.startswith('total ')).split()[-1])
assert dbest==best and example==hi*2**64+ex
assert latest==int(ref[-1].split()[-1])
assert max(row[0] for row in direct if row[-1])==best
drops=tagged(data,'first')
assert drops[-1][0]==latest
assert done==direct[5][-1]==sum(n for j,n in drops) and bad==0
print('all',len(ref),'replay stdout lines agree and every rejection and first-drop bin agrees')
for w,expected in [(example,129),(latestX,latest)]:
    y=w; j=0
    while y>=w and j<1053:
        if j<=81: assert y<=6*w
        y=(3*y+1)//2 if y%2 else y//2
        j+=1
    assert j==expected and y<w
    print('direct witness',w,'first drop',j,'value',y)
print('latest multiplicity',drops[-1][-1])
def totals(rows): return [sum(c) for c in zip(*rows)]
print('tree high low predecessor',*totals([r[2:5] for r in tree]))
weights=tagged(data,'weight')
assert len(weights)==77
for j,h,l,p in weights:
    if j<=60:
        assert [h,l,p]==[z*(15*B>>j) for z in tree[j][2:5]]
print('weighted tree high low predecessor',*totals([r[1:] for r in weights]))
assert sum(sum(r[1:]) for r in weights)+leaves==15*B
print('direct 76..81 high low predecessor',*totals([r[1:4] for r in direct[:6]]))
print('diagnostic 82..150 high low predecessor',*totals([r[1:4] for r in direct[6:]]))
cross=Counter({r[0]:r[1] for r in weights})
for j,h,_,_,_ in direct[:6]: cross[j]+=h
print('crossing step, odd inputs, starts before next cut')
for j,n in sorted(cross.items()):
    if n:
        k,=[k for k in range(j+1) if 6*2**j<3**k<9*2**j]
        print(j,k,n)
print('crossing starts',sum(cross.values()))
for line in lines('astra-0.txt'): assert line in lines('arithmetic.txt')
print('all common.py lines match')
