"""Cross-check the finite packet sieve by direct enumeration at smaller sizes."""
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import tempfile


# Case -> bits, prefix cost, verified counts, listed starts, two witnesses.
RECORDS = [
    (76, 54, (1209982081, 3315861755527168, 17301173862, 145521595), 1916,
     (111, 155, 203364080531851927314033), (92, 164, 117902582456921265293499)),
    (70, 48, (122106097, 334622258888704, 1745975946, 14698049), 489,
     (102, 140, 354172073333963693019), (90, 154, 733554162220819262889)),
    (70, 48, (122106097, 334622258888704, 1745959497, 14678913), 481,
     (101, 147, 9733129112159251611597), (98, 160, 223297712462017311336)),
]


@lru_cache(None)
def population(bits, target):
    if target <= 0:
        return 1, 2**bits
    a, b = population(bits-1, target-1)
    c, d = population(bits-3, target-3)
    return a+c, b+d


def parameters(case):
    # initial intercept, initial slope, odd subtraction
    return [(3, 3, 1), (2, 1, 1), (9, 9, 5)][case]


def orbit(y, delta):
    n = cost = 0
    while y % 2 or y % 8 == 0:
        if y % 2:
            y = (3*y-delta)//2
            cost += 1
        else:
            y = 9*y//8
            cost += 3
        n += 1
        assert n < 512
    return n, cost


def inspect(text, bits, first, second, case):
    base, stride, delta = parameters(case)

    def extract(pattern):
        return tuple(map(int, re.search(pattern, text).groups()))

    def sample(pattern):
        steps, cost, y = extract(pattern + r'steps=(\d+) cost=(\d+) y=(\d+)')
        assert orbit(y, delta) == (steps, cost)
        return steps, cost, y

    assert extract(r't<2\^(\d+); D=(\d+) K=(\d+)') == (bits, first, second)
    leaves, accepted, joins, replays = extract(
        r'Leaves (\d+), covering (\d+) after prefix, (\d+) joins, (\d+) replays')
    assert (leaves, accepted) == population(bits, first)
    threshold = first+second+2
    nmax, cmax = extract(r'Outside replays <= (\d+) steps, <= (\d+) cost')
    hits = {}
    for n, c, y in re.findall(r'^steps=(\d+) cost=(\d+) y=(\d+)$', text, re.M):
        n, c, y = map(int, (n, c, y))
        assert y not in hits and 0 <= y-base < stride*2**bits and (y-base) % stride == 0
        assert orbit(y, delta) == (n, c) and n >= threshold
        hits[y] = n, c
    assert nmax == threshold-1
    top = sample('Longest replay ')
    peak = sample('Highest cost replay ')
    assert top[0] > nmax and peak[1] > cmax
    assert top[0] == max(n for n, _ in hits.values())
    return (leaves, accepted, joins, replays), hits, top, peak


def direct(bits, first, second, extra, case):
    base, stride, delta = parameters(case)
    accepted = joins = replays = 0
    leaves = set()
    hits = {}
    threshold = first+second+2
    most = largest = (0, 0, 0)
    for t in range(2**bits):
        x = y = base+stride*t
        n = cost = 0
        while cost < first and (x % 2 or x % 8 == 0):
            if x % 2:
                x = (3*x-delta)//2
                cost += 1
            else:
                x = 9*x//8
                cost += 3
            n += 1
        if cost < first:
            continue
        accepted += 1
        leaves.add((t % 2**cost, cost))
        cut = cost+second
        while cost < cut and (x % 2 or x % 8 == 0):
            if x % 2:
                x = (3*x-delta)//2
                cost += 1
            else:
                x = 9*x//8
                cost += 3
            n += 1
        if cost < cut:
            # A truncated B can appear in the suffix index, then fail.
            if x % 2**(cut-cost) == 0:
                joins += 1
                replays += n+1 >= threshold
            continue
        joins += 1
        n, cost = orbit(y, delta)
        replays += n >= threshold or cost+3 > cut+extra
        if n >= threshold:
            hits[y] = n, cost
        if n > most[0]:
            most = n, cost, y
        if cost > largest[1]:
            largest = n, cost, y
    return (len(leaves), accepted, joins, replays), hits, most, largest


def run(bits, first, second, extra, case):
    cpp = Path(__file__).with_name("fifth_sieve.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/'verify')
        subprocess.run(['c++', '-O3', '-std=c++17', '-pthread', str(cpp),
                        f'-DBITS={bits}', f'-DFIRST={first}', f'-DSECOND={second}',
                        f'-DEXTRA={extra}', f'-DCASE={case}', '-o', binary], check=True)
        return subprocess.check_output([binary], text=True)


def small():
    for case in (0, 1, 2):
        params = (20, 13, 11, 8, case)
        output = run(*params)
        actual = inspect(output, 20, 13, 11, case)
        expected = direct(*params)
        assert actual == expected, (actual, expected)
        print('Case', case, 'direct check of', 2**20, 'starts', actual[0], actual[2:])


def records():
    for case, (bits, first, counts, _, top, peak) in enumerate(RECORDS):
        assert counts[:2] == population(bits, first)
        base, stride, delta = parameters(case)
        for n, cost, y in (top, peak):
            assert 0 <= y-base < stride*2**bits and (y-base) % stride == 0
            assert orbit(y, delta) == (n, cost)
        print('Record checks in case', case, top, peak)


if __name__ == '__main__':
    assert __debug__
    records()
    small()
