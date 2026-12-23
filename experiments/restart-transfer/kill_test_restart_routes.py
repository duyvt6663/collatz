"""Kill-test probes for restart-transfer candidate invariants via tools/kill_test.py.

Run from repository root:
    python3 -I -B tools/kill_test.py --on cycle --test experiments/restart-transfer/kill_test_restart_routes.py:symbolic_congruence_only
    python3 -I -B tools/kill_test.py --on trajectory --test experiments/restart-transfer/kill_test_restart_routes.py:unsigned_step_bounds
    python3 -I -B tools/kill_test.py --on trajectory --test experiments/restart-transfer/kill_test_restart_routes.py:positive_settled_bounds
"""
from fractions import Fraction


def symbolic_congruence_only(orb) -> bool:
    """Route probe 1 (cycle): checks only 2-adic parity congruences of the parity word
    along the orbit (every odd step is 1 mod 2 in Z_(2), every even step is 0 mod 2 in Z_(2)).
    Expected verdict: DEAD (rational cycles and mirror/3n+k cycles pass!)."""
    for v, p in zip(orb.values, orb.parity):
        q = Fraction(v)
        if q.denominator % 2 == 0:
            return False
        res = (q.numerator * pow(q.denominator, -1, 2)) % 2
        if res != p:
            return False
    return True


def unsigned_step_bounds(orb) -> bool:
    """Route probe 2 (trajectory): checks integrality + exact step magnitudes
    |2*x_{t+1} - 3*x_t| == 1 on odd steps and 2*x_{t+1} == x_t on even steps,
    WITHOUT distinguishing +1 (Settled, 3n+1) from -1 (Maximal, 3n-1 mirror).
    Expected verdict: DEAD (flagged by mirror 3n-1!)."""
    vals = orb.values
    for i, p in enumerate(orb.parity):
        x, y = vals[i], vals[i + 1]
        if not isinstance(x, int) or not isinstance(y, int):
            return False
        if p == 1:
            if abs(2 * y - 3 * x) != 1:
                return False
        else:
            if 2 * y != x:
                return False
    return True


def positive_settled_bounds(orb) -> bool:
    """Route probe 3 (trajectory): checks exact 3n+1 positive-integer step equations
    (2*x_{t+1} == 3*x_t + 1 on p=1, 2*x_{t+1} == x_t on p=0, x_t > 0 integer) AND
    the exact one-sided positive-integer orbit sandwich analogous to Window.Reads.bounds:
    2^t * x_t >= 3^{odd_t} * x_0 and 2^t * (x_t + 1) <= 3^{odd_t} * (x_0 + 1) is NOT true on even steps,
    rather step-by-step exact 2-adic decoding of x_0 mod 2^t from parity word + +1 sign!
    Expected verdict: SURVIVES (separates all 7 fake families)."""
    vals = orb.values
    if not vals or not isinstance(vals[0], int) or vals[0] <= 0:
        return False
    for i, p in enumerate(orb.parity):
        x, y = vals[i], vals[i + 1]
        if not isinstance(x, int) or not isinstance(y, int) or x <= 0:
            return False
        if x % 2 != p:
            return False
        if p == 1:
            if 2 * y != 3 * x + 1:
                return False
        else:
            if 2 * y != x:
                return False
    return True
