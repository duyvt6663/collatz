"""Exact finite compatibility tests. Run with python3 residue.py."""
from fractions import Fraction as Q

def check(X, depth):
    states = {X: 0}
    best = {X}
    connected = {X}
    z = Q(X)
    bad = False
    failures = 0
    for n in range(1, depth+1):
        old = max(states.values())
        least = min(best)
        states = {**{2*y:c for y,c in states.items()},
                  **{(2*y-1)//3:c+1 for y,c in states.items() if y%3==2}}
        count = max(states.values())
        b = count-old
        best = {y for y,c in states.items() if c==count}
        connected = {y for y in best
                     if ((3*y+1)//2 if y%2 else y//2) in connected}
        z = (2*z-b)/3**b
        D = 2*least - 3**b*min(best) - b
        assert (D<0) == (b==1 and least%3!=2)
        bad |= D<0
        failures += bad
        assert min(best)>=z
        assert (not bad) == (z.denominator==1) == (min(best)==z) == bool(connected)
        assert not connected or connected == {min(best)}
        if X==11 and n<=6:
            print(n, b, sorted(best), D, z)
    return failures

if __name__ == "__main__":
    print("depth b winners D z")
    print("incompatible out of", 512*22, sum(check(X,22) for X in range(1,513)))
