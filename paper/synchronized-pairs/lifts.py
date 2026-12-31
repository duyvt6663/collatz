"""Sharp ages for the specified half-size branch after two halvings."""


def threshold(a, A=None):
    """Extra odd inversions for a smaller start or a signed comparison."""
    if a < 7 or A is not None and A <= 8:
        raise ValueError("need a >= 7 and, for the signed test, A > 8")
    B = (a+1)//2
    d = 1
    while True:
        k = d.bit_length()-1
        if A is None:
            if 3**d > 2**(d+B):
                return d
        elif 27**d >= 8**(d+B)*A**3*2**k*(k+1)*(k+2):
            return d
        d += 1


def witness(a, b, A=None):
    """Least positive u in the equality progression, with x, y, v, r, z."""
    if b < 1:
        raise ValueError("the second odd run must be nonempty")
    d = threshold(a, A)
    B = (a+1)//2
    c = 7 if a%2 else 5
    n, q = 2**(b+4), 3**d
    low = ((1 << (b+2))*3**b-3)*pow(3**a, -1, n) % n
    trits = (c-1)*pow(2**(a+B), -1, q) % q
    u = low+n*((trits-low)*pow(n, -1, q) % q)
    x = 2**a*u-1
    y = (3**a*u-1)//4
    v = (y-1)//2
    r = 2**(a+B)*u-c
    z = 2**d*((r+1)//q)-1
    return x, y, v, r, z


def count_path(x, steps):
    odd = 0
    for _ in range(steps):
        odd += x%2
        x = (3*x+1)//2 if x%2 else x//2
    return x, odd


def replay(a, b, A=None):
    d = threshold(a, A)
    B = (a+1)//2
    x, y, v, r, z = witness(a, b, A)
    assert 0 < z < x < v
    assert count_path(x, a+2) == (y, a) and y%2
    assert count_path(y, b+2) == count_path(v, b+1)
    assert count_path(y, b+2)[1] == b
    assert count_path(z, d) == (r, d)
    assert count_path(r, a+3+B) == (v, a)
    age = a+3+B+d
    left, j = count_path(x, a+b+4)
    right, k = count_path(z, age+b+1)
    assert left == right and j-k == -d
    return d, age, x, v, z


if __name__ == "__main__":
    for level in (None, 24, 96):
        print("A, extra odds, age to v, x, v, z", level, *replay(7, 1, level))
