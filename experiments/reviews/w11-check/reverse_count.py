"""Recompute N13 by backward induction on the cumulative division exponent."""
from fractions import Fraction

slope = Fraction(217976794617, 137528045312)
cuts = sorted({(-j*slope) % 1 for j in range(45)}) + [Fraction(1)]
answer = 0
for left, right in zip(cuts, cuts[1:]):
    width = 44247*2**60 * (Fraction(7, 5)*(right-left) + Fraction(10, slope.denominator))
    # For each exponent sum s and remaining budget b, terminal payoff is
    # b times the maximum possible number of integer starts.
    values = {s: [b*(1+int(width/2**(s+1))) for b in range(71)]
              for s in range(44, int(left+44*slope)+1)}
    for j in range(44, 0, -1):
        prev = {}
        cumulative = [0]*71
        turns = int(left+j*slope)
        for s in reversed(range(j, turns+1)):
            # Minimal cost evaluated at the right-hand limit of phase.
            factor = 1 + right + j*slope - turns
            charge = int(16*(1-Fraction(1, 2**(turns-s)))/factor)
            for b in range(charge, 71):
                cumulative[b] += values[s][b-charge]
            # All allowed next exponent sums exceed the previous one.
            if s-1 <= int(left+(j-1)*slope):
                prev[s-1] = cumulative.copy()
        values = prev
    answer += values[0][70]
print(answer)
assert answer == 565835263630
