"""W100's mark test in its mirrored form (largest winner, residue 1 mod 3) along the two
nontrivial 3n-1 cycles, endpoint on the cycle, depth = whole laps.  Also lists the adjacent
opposite-parity ties that W101 predicts at every zero bit."""
from tree import T, exact_winners
for X, lap, laps in ((5, 3, 12), (17, 11, 6)):
    N = lap*laps
    C, M, _ = exact_winners(X, N, sign=-1)
    marks = [d for d in range(1, N+1) if C[d]-C[d-1] == 1 and max(M[d-1]) % 3 != 1]
    zeros = [d for d in range(1, N+1) if C[d]-C[d-1] == 0]
    adj = sum(any(y+1 in M[d] or y-1 in M[d] for y in M[d]) for d in zeros)
    print("cycle through", X, "depth", N, "marks at depths", marks, "| zero bits", len(zeros),
          "with adjacent winners", adj)
    print("   winners at the first zero depths:", [(d, sorted(M[d])[:4]) for d in zeros[:3]])
