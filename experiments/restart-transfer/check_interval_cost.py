"""Check the uniform inverse cost and the interval contact construction."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def test_contact(g):
    # Use the four-step policy independently of the accelerated bound.
    t = 4*g
    q = 1 << t
    r = pow(3**g, -1, q)
    w = (3**g*r-1)//q
    v = w
    for _ in range(g):
        d = next(i for i in range(1, 5) if (v << i) % 9 in (4, 7))
        v = (((v << d)-1)//3) << (4-d)
    assert 1 <= v < r < q and r-v < 1 << (t-g)
    a, b = q, v
    for _ in range(t):
        assert a % 2 == 0
        if b % 2:
            a, b = 3*a//2, (3*b+1)//2
        else:
            a, b = a//2, b//2
    assert (a, b) == (3**g, w)


if __name__ == '__main__':
    assert __debug__
    for gap in range(1, 129):
        test_contact(gap)
    print('128 all-lift contacts checked')
    with TemporaryDirectory() as folder:
        exe = Path(folder)/'interval_cost'
        source = Path(__file__).resolve().with_name('interval_cost.cpp')
        run(['c++', '-std=c++17', '-O3', str(source), '-o', str(exe)], check=True)
        run([str(exe)], check=True)
