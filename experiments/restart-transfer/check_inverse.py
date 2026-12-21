"""Compare the proposed record rule with unrestricted shortcut iteration."""
from collections import Counter
from itertools import product


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def predicted(q):
    # Include the three ticks witnessing the first failure to improve.
    m = q
    rows = []
    profile = [m]
    while True:
        if m % 3 == 2:
            z = (2*m-1)//3
            assert 0 < z < m and step(z) == m
            rows.append("A")
        elif m % 9 == 4:
            z = (8*m-5)//9
            assert 0 < z < m and step(step(step(z))) == m
            profile.extend([m, m])
            rows.append("B")
        else:
            profile.extend([m]*3)
            break
        m = z
        profile.append(m)
    return rows, profile


def separation():
    total = 0
    for k in range(9):
        for prefix in product("AB", repeat=k):
            word = ''.join(prefix)+'B'
            bits = ''.join('1' if a == 'A' else '110' for a in word)
            modulus, residue = 8, 7
            for bit in bits[::-1]:
                modulus *= 2
                if bit == '0':
                    residue *= 2
                else:
                    residue = (2*residue-1)*pow(3, -1, modulus) % modulus
            for h in (2, 17, 61, 127):
                r = (8*residue+1)*pow(3**h, -1, 8*modulus) % (8*modulus)
                assert 0 < r < 8*modulus and r % 2
                m, rem = divmod(3**h*r-1, 8)
                assert rem == 0 and m % 9 == 1 and m % modulus == residue
                z = 2**h*r-1
                x = z
                for b in '1'*h+'000':
                    assert x % 2 == int(b)
                    x = step(x)
                assert x == m
                for b in bits:
                    assert x % 2 == int(b)
                    x = step(x)
                assert x % 72 == 31
                rows, profile = predicted(x)
                assert rows == list(reversed(word)) and profile[-1] == m
                total += 1
    return total


def first_slow_record(rows, m):
    # rows read backwards, so a non-final forward B lies beyond index 0.
    if m % 81 == 10:
        return (64*m-73)//81, 'direct'
    if m % 81 == 60 and 'B' in rows[1:]:
        return (64*m-33)//81, 'alternative'
    return m, 'none'


def main():
    cap = 65536
    # The minimum at every date is <=q. Testing all starts up to cap
    # suffices even if a trajectory temporarily leaves this interval.
    depth = max(len(predicted(q)[1]) for q in range(1, cap+1))-1
    best = list(range(cap+1))
    forward = list(best)
    cases = Counter()
    tests = 0
    records = [[] for _ in range(cap+1)]
    for i in range(max(40, depth)+1):
        for a, q in enumerate(forward):
            if 0 < q <= cap and a < best[q]:
                records[q].append((i, a))
                best[q] = a
        forward = [step(x) for x in forward]
    gaps = []
    slow = Counter()
    for q in range(1, cap+1):
        rows, profile = predicted(q)
        actual = q
        table = dict(records[q])
        for i, val in enumerate(profile):
            actual = table.get(i, actual)
            assert actual == val, (q, i, actual, val)
            tests += 1
        m = profile[-1]
        next_min, kind = first_slow_record(rows, m)
        for delta in (4, 5, 6):
            i = len(profile)-4+delta
            actual = table.get(i, actual)
            assert actual == (next_min if delta == 6 else m), (q, m, rows, delta, actual)
        if kind != 'none':
            x = next_min
            for _ in range(len(profile)-4+6):
                x = step(x)
            assert x == q
        slow[kind] += 1
        cases.update(rows)
        if best[q] < profile[-1]:
            gaps.append((q, profile[-1], records[q]))
    assert predicted(1) == ([], [1, 1, 1, 1])
    assert predicted(2) == (['A'], [2, 1, 1, 1, 1])
    assert gaps
    print('Inverse minima:', cap, 'targets,', tests, 'dates,', dict(cases), 'max depth', depth)
    print('At six ticks:', dict(slow))
    print('Later improvements by depth', max(40, depth), len(gaps), 'first', gaps[0])
    print('First delayed improvement in 31 mod 72:', next(x for x in gaps if x[0] % 72 == 31))


if __name__ == "__main__":
    main()
    print('Separation checks', separation())
