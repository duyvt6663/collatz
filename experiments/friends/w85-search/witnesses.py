"""Check each plus-rule cutoff by exhibiting a real positive predecessor."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

B = 2075 << 60
# Read the actual production tables via small temporary translation units.
ASTRA = r"""
int main() {
    prepare();
    for (int k=0; k<=K; k++)
        for (int r=0; r<int(power[k]); r++)
            cout << (k<K ? small[k][r] : table[r].factor) << '\n';
}
"""
OWN = r"""
int main() {
    setup();
    for (int k=0; k<=digits; k++)
        for (auto v:threshold[k])
            std::cout << Word(v>>64) << ' ' << Word(v) << '\n';
}
"""


def read_table(astra):
    source = 'astra/fast.cpp' if astra else 'independent.cpp'
    cpp = Path(source).read_text().split('int main(')[0] + (ASTRA if astra else OWN)
    with TemporaryDirectory() as d:
        path = Path(d)/'table.cpp'
        path.write_text(cpp)
        binary = Path(d)/'table'
        run(['c++','-std=c++17','-O2','-pthread',path,'-o',binary],check=True)
        lines = run([binary],capture_output=True,text=True,check=True).stdout.splitlines()
    for line in lines:
        if astra:
            yield (B>>30)*int(line)
        else:
            hi,lo = map(int,line.split())
            yield (hi<<64)+lo


def witness(y, k, steps, astra):
    if y<B:
        return y,0
    # An odd inversion multiplies y+1 by at least 2/3. Even ones increase it.
    if not steps or (y+1)<<k >= (B+1)*3**k:
        return None
    for t in range(1,1+(min(steps,2*k) if astra else steps)):
        z,rem = divmod((y<<t)-1,3)
        if rem:
            continue
        assert z>0 and z%2
        sub = witness(z,k-1,steps-t,astra)
        if sub:
            start,length = sub
            return start,length+t
    return None


def check(astra):
    limits = read_table(astra)
    count = nontrivial = longest = 0
    for k in range(9 if astra else 10):
        for r in range(3**k):
            limit = next(limits)
            assert limit>=B
            y = limit-1-(limit-1-r)%(3**k)
            assert 0<y<limit<=y+3**k and y%3**k==r
            path = witness(y,k,72 if astra else 24,astra)
            assert path, (k,r,y)
            z,length = path
            assert 0<z<B
            odds = 0
            for _ in range(length):
                odds += z%2
                z = (3*z+1)//2 if z%2 else z//2
            assert z==y and odds<=k
            count += 1
            nontrivial += y>=B
            longest = max(longest,length)
    assert next(limits,None) is None
    print('W86' if astra else 'independent', 'checked',count,
          'nontrivial',nontrivial,'longest witness',longest)


if __name__=='__main__':
    check(True)
    check(False)
