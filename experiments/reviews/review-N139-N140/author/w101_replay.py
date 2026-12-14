"""Check the local identities without assuming any escape exists."""


def advance(x: int, length: int) -> list[int]:
    odds = 0
    for _ in range(length):
        odds += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    return [x, odds]


def check(u: int) -> int:
    k = ((u+1) & -(u+1)).bit_length()-1
    z, count = advance(u, k)
    assert count == k and z % 2 == 0
    assert advance(u-1, k) == [(z-2)//3, k-1]
    if z % 4 == 0:
        assert advance(u-1, k+2) == advance(u, k+2) == [z//4, k]
        return 0
    assert advance(2*u+1, k+3) == advance(2*u, k+3) == [(3*z+2)//4, k+1]
    assert advance(4*u+1, 3) == advance(4*u, 3) == [(3*u+1)//2, 1]
    assert 2 in (u % 3, 2*u % 3, (4*u+2) % 3)
    return 1


if __name__ == '__main__':
    samples = [*range(3, 2**16, 2), *(2**k-1 for k in [17, 63, 128, 501])]
    second = sum(map(check, samples))
    print(f'{len(samples)} odd inputs, {len(samples)-second} first case, {second} second case')
    assert all(2 in (r % 3, 2*r % 3, (4*r+2) % 3) for r in range(3))
