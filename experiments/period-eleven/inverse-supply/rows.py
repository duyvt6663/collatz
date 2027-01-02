"""Two simultaneous first contacts on each binary progression.

Set h=12 for ROWS or h=20 for EXTRA. First track x=p+h against x+4
and p. At a given time let X be the current x-state, B the other state,
d the excess rank of B, and c=3^(-min(0,d))*B - 3^max(0,d)*X.
A proposed next bit b of X forces the other bit e=(b+c) mod 2.
Set D=d+e-b. The new scaled difference is
 (3^(max(0,-D)+e-max(0,-d))*c + 3^max(0,-D)*e - 3^max(0,D)*b) / 2.
The initial differences are (0,4) and (0,-h). Accept (0,0) for the
first difference only. Then switch the reference to p and continue
until the remaining pair also reaches (0,0). Each prescribed parity word
gives one binary residue by lifting one bit at a time.

Search heuristics confined each reference rank to the least growing rank
through two more. They kept all three paths growing, used up to six odd
inversions as a quick lower-predecessor filter and retained
promising states in a bounded list. Only the resulting certificates
matter. This replay checks path properties directly, independently of the
search. A separate check handles smaller predecessors of arbitrary rank.
"""
assert __debug__

# Base, final time, final rank, final state, earlier pair time and pair rank.
ROWS = (
    (2303086471572631655833236311548522010401775, 145, 92,
     4056171481083388719037763519699229901757081, 40, 26),
    (4702132308881597429268962420783611920108673445813231, 172, 109,
     7968055591375734585981898193432941343685653658224768, 38, 25),
)
EXTRA = (
    128075150086111153822364271206243516370626057461707144674351878890215,
    227, 144,
    301381463443317619322221792079894455417473179165815869398623733521985,
    45, 30,
)


def path(x, n):
    a = 0
    for _ in range(n):
        a += x % 2
        x = (3*x+1)//2 if x%2 else x//2
    return x, a


def check_separation():
    """Every W16402 binary certificate would give five through age 22."""
    p = 2482919
    z, A = path(p,22)
    assert (z,A) == (25482559,16)
    stack = [(z,0,0)]
    retained = []
    while stack:
        x,n,k = stack.pop()
        slope = (1 << n)*3**(A-k)
        if slope <= 1 << 23:
            assert path(x,n) == (z,k)
            retained.append((n,k,x,slope))
        # Final n+16-k <= 23. Odd inversions preserve this sum.
        if n+16-k < 23:
            stack.append((2*x,n+1,k))
        if k < 16 and x%3 == 2:
            stack.append(((2*x-1)//3,n+1,k+1))
    assert sorted(retained) == [
        (7,6,4474303,7558272),
        (18,13,4189927,7077888),
        (21,15,3724379,6291456),
        (22,16,2482919,4194304),
        (23,16,4965838,8388608),
        (23,16,4965839,8388608),
    ]
    assert 8707129344 % (1 << 14) == 0
    assert 64755288687 % (1 << 14) == 2671
    assert p % (1 << 14) == 8935


def check(row, lift=0):
    base, J, A, Y, pair, rank = row
    assert 20 < base < 1 << J and lift >= 0
    p = base + (lift << J)
    h = 20 if row == EXTRA else 12
    values = [p, p+h, p+h+4]
    ranks = [0]*3
    first_runs = [None]*3
    for i in range(J):
        data = list(zip(values, ranks))
        assert data[0] not in data[1:]
        assert (data[1] == data[2]) == (i >= pair)
        if i == pair:
            assert ranks[1] == ranks[2] == rank
        if i == J-1:
            assert ranks == [A-1, A, A]
            assert [v%2 for v in values] == [1,0,0]
        for k,v in enumerate(values):
            if not v%2 and first_runs[k] is None:
                first_runs[k] = i
                assert v%4 == 2
            ranks[k] += v%2
            values[k] = (3*v+1)//2 if v%2 else v//2
            assert 3**ranks[k] > 2**(i+1)
    assert first_runs == ([3,2,8] if row == EXTRA else [4,2,10])
    assert ranks == [A]*3
    assert values == [Y + 3**A * lift]*3
    assert 1000 * 2**J * values[0] < 1001 * 3**A * p
    assert 2*1000**2*100 > 192*1001**2
    # Two alternative tests through age 31 from W16383 must fail.
    for c in (3,5):
        assert path(2*p-c,32) != path(p,31)
    if row == EXTRA:
        assert p % (1 << 26) == 2482919
        assert [path(v,31+(v!=p))[1] for v in (p,2*p-3,2*p-5)] == [24,16,14]
    else:
        # The first two progressions lie in W16402's example at age 10.
        assert p % 1024 == 1007
        assert p % (1 << 26) == 42621935
    return p, J, A, values[0]


if __name__ == '__main__':
    check_separation()
    for row in (*ROWS,EXTRA):
        print(check(row))
        for lift in (1,37,10**30):
            check(row, lift)
