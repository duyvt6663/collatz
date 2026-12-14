"""Exhaustive finite controls and W86 residue comparison. Run from this directory."""
from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

exe = sys.argv[1] if len(sys.argv)>1 else './independent'


def get(args, label):
    p = run(list(map(str,args)), capture_output=True, text=True)
    lines = p.stdout.splitlines()
    assert p.returncode in (0, 1) and lines, (args,p.stderr)
    n = int(lines[-1].split()[-1])
    assert p.returncode == bool(n), args
    values = set()
    for line in lines[:-1]:
        key, value = line.split()
        assert key == label and int(value) not in values
        values.add(int(value))
    return values, lines[-1]


def compare20():
    # Use a temporary instrumented build to obtain the residue set, single worker.
    s = Path('astra/fast.cpp').read_text()
    assert s.count('H=72,') == s.count('if(j==H){') == 1
    s = s.replace('H=72,','H=20,').replace('if(j==H){','if(j==H){cout<<"r "<<L(r)<<endl;')
    with TemporaryDirectory() as d:
        source = Path(d)/'list.cpp'
        source.write_text(s)
        binary = Path(d)/'list'
        run(['c++','-O3','-std=c++17','-pthread',source,'-o',binary], check=True)
        reference, stats = get([binary,1], 'r')
        print('W86 H=20', stats)
        assert len(reference)==1088
    for k in (8,9):
        residues, stats = get([exe,1,0,1,20,20,k,24], 'r')
        assert reference == residues
        print(f'independent H=20 K={k}', stats, 'identical residues')


def survives(y, B, sign, k, h):
    # Literal inverse tree. Verify every odd inverse by a forward step.
    if y < B:
        return False
    if not h:
        return True
    if k and (2*y-sign)%3==0:
        p = (2*y-sign)//3
        assert p>0 and p%2 and (3*p+sign)//2==y
        if not survives(p,B,sign,k-1,h-1):
            return False
    return survives(2*y,B,sign,k,h-1)


def brute(B, sign, steps, digits, back):
    # Also visit starts eliminated by the one-term bound.
    for x in range(B|1,2*B,2):
        y, a, total = x, 0, Fraction()
        for n in range(steps+1):
            if not survives(y,B,sign,min(a,digits),back):
                break
            if n==steps:
                yield x
            elif y%2:
                total += Fraction(B,y)
                a += 1
                if 625*total <= 343*a:
                    break
                y = (3*y+sign)//2
            else:
                y //= 2


def test(B, sign, depth, steps, k, h):
    found, stats = get([exe,1,B,sign,depth,steps,k,h], 'x')
    literal = set(brute(B,sign,steps,k,h))
    # Any slack must go in the direction of retaining more integers.
    assert literal <= found, (B,sign,steps,sorted(literal-found))
    slack = {389} if (B, sign, depth, steps)==(256,-1,4,4) else set()
    assert found-literal == slack, (B,sign,steps,sorted(found-literal))
    if steps>depth:
        assert 2**depth >= B
        assert len(found)==int(stats.split()[-1])
    print(f'B={B} sign={sign:+d} H={depth} N={steps} K={k} d={h}',
          stats, f'kept={len(found)} brute={len(literal)} extra={len(found-literal)}')
    return found


if __name__=='__main__':
    compare20()
    for sign in (1,-1):
        for B in (256,4096,65536):
            depth = B.bit_length()-1
            test(B,sign,depth//2,depth//2,5,10)
            test(B,sign,depth,depth+3,5,10)
            assert not test(B,sign,depth,50,5,10)
    for B, expected in [(1,{1}),(5,{5,7}),(17,set())]:
        result = test(B,-1,12,220,9,24)
        assert result == expected
        print('remaining starts',sorted(result))
