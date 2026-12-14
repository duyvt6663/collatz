"""Exercise the original split and table in isolation against integer oracles.

Compile a temporary test translation unit, leaving the copied source untouched.
The injected visit marks the class, checks its two coefficients, then returns.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os

assert __debug__
src = Path('orig/fixedtie.cpp').read_text()
signature = 'void visit(I r,I power,I value,Stats& st){'
assert src.count(signature) == 1
a, b = src.split(signature)
a += r"""
#include <bitset>
#include <set>
#include <vector>

std::bitset<1<<27> marked;
I populations[2]{};

I literal(I z, int n, I& p, bool& good) {
    p=1;
    good=true;
    for(int k=1; k<=n; ++k){
        if(z%2) {
            z += z/2 + 1;
            p *= 3;
        } else z /= 2;
        if(p <= (I(1)<<k)) {good=false; break;}
    }
    return z;
}
"""
a += signature + r"""
    assert(r < (1<<27) && !marked.test(r));
    marked.set(r);
    I slope;
    bool valid;
    I out = literal(r,27,slope,valid);
    assert(valid && value==out && power==slope);
    // Confirm finite range populations independently at both inclusive caps.
    populations[0] += 1+(76154559488ULL-r)/(1<<27);
    populations[1] += 1+(101157272576ULL-r)/(1<<27);
    return;
"""
# Replace only the harness. Run the four workers sequentially for the bitmap.
a += b[:b.index('int main()')]
a += r"""
int main() {
    setup();
    std::set<I> expected;
    for(I target : {139105294994ULL,184775702690ULL}){
        std::vector<I> layer{target};
        std::printf("inverse sizes %llu:",(unsigned long long)target);
        for(int j=1;j<=10;++j){
            std::vector<I> before;
            for(I v : layer){
                before.push_back(v*2);
                if((v*2-1)%3==0)before.push_back((v*2-1)/3);
            }
            for(I z : before)expected.insert(z%1024);
            std::printf(" %zu",before.size());
            layer.swap(before);
        }
        std::puts("");
    }
    for(I r=0;r<1024;++r) {
        assert(tab[r].flag==expected.count(r));
        I x=r, y=r+1024;
        for(int j=0;j<10;++j) {
            x=(x%2 ? x+x+x+1 : x)/2;
            y=(y%2 ? y+y+y+1 : y)/2;
        }
        assert(tab[r].add==x && tab[r].mul==y-x);
    }
    std::printf("flags %zu of 1024\n",expected.size());
    for(int i=0;i<4;++i) {
        size_t start = marked.count();
        run(i);
        std::printf("worker %d: %zu\n",i,marked.count()-start);
    }
    for(I r=0;r<(1<<27);++r) {
        I slope;
        bool valid;
        literal(r,27,slope,valid);
        assert(valid == marked.test(r));
    }
    std::printf("all %u residues matched, %zu passed, populations %llu %llu\n",
        1<<27,marked.count(),(unsigned long long)populations[0],
        (unsigned long long)populations[1]);
}
"""
with TemporaryDirectory(dir=Path.cwd()) as tmp:
    exe = Path(tmp) / 'audit'
    run(['clang++', '-std=c++17', '-O3', '-pthread', '-x', 'c++', '-', '-o', exe],
        text=True, input=a, check=True, env=dict(os.environ, TMPDIR=tmp))
    run([exe], check=True)
