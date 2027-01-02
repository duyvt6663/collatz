"""Exact checks for the all-height supplement. Use python3 -I -B height.py."""
from fractions import Fraction as Q
from math import isqrt

assert __debug__
tail = Q('2.445')
goal = Q('1.8')


def up_sqrt(t):
    den = 10**10
    k = isqrt(int(t * den**2))
    return Q(k+1,den)


def test(branch, q, cube, front, threshold=goal):
    # Bound (3*front/4 + tail*sqrt(cube/2^q))/cube^(2/3) from above.
    cube, front = Q(cube), Q(front)
    numerator = 3*front/4 + tail * up_sqrt(cube/2**q)
    assert numerator**3 < threshold**3 * cube**2
    print(branch, "cube >=",cube,"q",q,"upper <",threshold)


rt = up_sqrt(Q(2))
# With t = 1/sqrt(2), theta = t/8. Upper the numerator by
# replacing t with 1/rt and lower 1-t by replacing t with rt/2.
assert rt < 2 and 9*(1-1/(8*rt)) < (4*tail*(1-rt/2))**2
assert Q(9,4) + Q(5,4*29) < Q(5,2)
assert Q(5,4)**3 < 2
test("at least three", 0, 10, 0)
test("exactly two", 1, 6, 2)
test("one, then at least four", 1, Q(25,8), 1)
test("one, then at most two", 2, 2, Q(3,2))
test("one, three, at most ten", 3, Q(18,8), Q(19,8))
test("one, three, at least eleven", 2, Q(157,64), Q(7,4))
test("positive first lag", 0, 8, 0, Q('1.73'))
test("zero first lag, singleton", 1, 4, 1, Q('1.73'))
test("zero first lag, at least two", 0, 9, 0, Q('1.73'))

# Early dates use the all-odd run and its opening companion.
assert Q(5,4)*Q(3,2) - 1 < goal
# Optional sharper number using W16383 section 6.1.
assert Q(5,4)*Q(73400172931,68719476736)-1 < Q('.336')
assert Q(339,1000)*goal < Q('.611')
assert Q(338587,10**6)*goal < Q('.60946')

# W16423 section 5 (squares.py) with the full opening in W16424 section 9.1.
first = (1+Q(1,4**5))/((1-Q(1,4**6))*(1-Q(1,4**2)))
assert first == Q(2624,2457)
later = Q('2.259') - 5*first/4
err = Q(1,2**24)
compact = Q(69554795937835763453,205426954327818240000)
assert (1+err)**2*compact+err < Q('.338587')
assert later*Q('.338587') < Q('.31287')
assert later*Q('.556687')/2 < Q('.25721')
print("small height later weight <", later, "finite .31287, limiting .25721")
