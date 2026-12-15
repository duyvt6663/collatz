"""Local competitors and reverse paths, no Collatz escape hypothesis."""
from replay import T


def parents(z):
    yield 2*z
    if z%3 == 2:
        yield (2*z-1)//3


def short(z, y, depth):
    nodes = {z}
    for _ in range(depth):
        nodes = {p for w in nodes for p in parents(w)}
        if min(nodes) < y:
            return True
    return False


def low(z, y, depth):
    paths = [(z,)]
    for _ in range(depth):
        paths = [seq+(p,) for seq in paths for p in parents(seq[-1])
                 if 3*p < 32*y+46 and (p%3 != 0 or p<y)]
        for seq in paths:
            if seq[-1] < y:
                return seq
    return paths[0] if paths else ()


def check():
    pairs = quick = forced = 0
    for y in range(21,20001,2):
        for z in {p for v in [T(y)-2,T(y)+2] for p in parents(v)}:
            assert abs(T(z)-T(y)) == 2
            pairs += 1
            if short(y,y,3) or short(z,y,3):
                quick += 1
            else:
                forced += 1
                assert not low(z,y,5)
    print('pairs, short, no low extension',pairs,quick,forced)
    for gap in range(2,18,2):
        for y in range(10001,10001+2*3**6,2):
            if short(y,y,3):
                continue
            found = False
            for z in sorted(p for v in [T(y)-gap,T(y)+gap] for p in parents(v)):
                if z<=y or short(z,y,3):
                    continue
                seq = low(z,y,5)
                if seq:
                    print('gap, y, reverse path',gap, y,seq)
                    found = True
                    break
            if found:
                break
        else:
            print('no sample witness',gap)


if __name__ == '__main__':
    check()


def four():
    from replay import path
    x, y, d = 9371, 10011, 11
    X, U = path(x,d+4), path(y,4)
    assert y < min(X[1:d+4]) and max(X[1:d+4]) < 6*y
    assert abs(X[d+1]-U[1]) == 4
    assert y%3 == 0
    for i in range(4):
        assert not short(X[d+i],y,d+i-1)
    assert X[d+4] == 5630 < y
    print('first times',list(range(d,d+4)),X[d:], U)


if __name__ == '__main__':
    four()
